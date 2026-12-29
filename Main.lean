import Collectives
import Lean.Data.Json

open Lean Collectives

private def fields (j : Json) (allowed : List String) : Except String Nat := do
  let obj ← j.getObj?
  for (key, _) in obj.toList do
    unless allowed.contains key do throw s!"unknown field {key}"
  return obj.size

private def event (j : Json) : Except String (Event × Nat) := do
  let size ← fields j ["op","dtype","input","output","send","recv","root"]
  let op : Op ← match ← j.getObjValAs? String "op" with
    | "all_reduce" => pure .allReduce
    | "all_gather" => pure .allGather
    | "reduce_scatter" => pure .reduceScatter
    | "all_to_all" => pure .allToAll
    | "broadcast" => pure .broadcast
    | "send_recv" => pure .sendRecv
    | _ => throw "unknown operation"
  let dtype : DType ← match ← j.getObjValAs? String "dtype" with
    | "int32" => pure .int32
    | "int64" => pure .int64
    | _ => throw "expected int32 or int64"
  let input ← j.getObjValAs? (List Int) "input"
  let output ← j.getObjValAs? (List Int) "output"
  let counts := fun key => if (j.getObjVal? key).isOk then
    j.getObjValAs? (List Nat) key else pure []
  let send ← counts "send"
  let recv ← counts "recv"
  let root ← if (j.getObjVal? "root").isOk then some <$> j.getObjValAs? Nat "root" else pure none
  if input.length > 4096 || output.length > 4096 || send.length > 64 || recv.length > 64 then
    throw "event exceeds limits"
  return (⟨op,dtype,input,output,send,recv,root⟩,size)

private def readCapture (path : String) : IO String :=
  IO.FS.withFile path .read fun file => do
    let mut bytes := ByteArray.empty
    repeat
      let chunk ← file.read 65536
      if chunk.isEmpty then break
      if bytes.size + chunk.size > 2097152 then throw (IO.userError "input exceeds 2 MiB")
      bytes := bytes ++ chunk
    let some raw := String.fromUTF8? bytes | throw (IO.userError "expected UTF-8")
    return raw

private def decode (raw : String) : Except String Collectives.Trace := do
  let mut colons := 0
  let mut depth := 0
  let mut quoted := false
  let mut digits := 0
  for c in raw do
    if c == '\\' then throw "unsupported escape"
    if c == '"' then quoted := !quoted
    else if !quoted then
      if c == ':' then colons := colons + 1
      if c == '{' || c == '[' then depth := depth + 1
      if depth > 6 then throw "unexpected nesting"
      if c == '}' || c == ']' then depth := depth - 1
      if c == 'e' || c == 'E' || c == '.' then throw "use plain integers"
      digits := if c.isDigit then digits + 1 else 0
      if digits > 20 then throw "too many digits"
  let j ← Json.parse raw
  let mut count ← fields j ["version","group","ranks"]
  unless (← j.getObjValAs? Nat "version") == 1 do throw "expected version 1"
  let group ← j.getObjValAs? (List Nat) "group"
  let rs ← j.getObjValAs? (List Json) "ranks"
  if group.length > 64 || rs.length > 64 then throw "at most 64 participants"
  let mut ranks := #[]
  for r in rs do
    count := count + (← fields r ["rank","events"])
    let events ← r.getObjValAs? (List Json) "events"
    if events.length > 256 then throw "at most 256 events per rank"
    let mut es := #[]
    for e in events do
      let (x,n) ← event e
      count := count + n
      es := es.push x
    ranks := ranks.push (Rank.mk (← r.getObjValAs? Nat "rank") es.toList)
  if count != colons then throw "duplicate field"
  return ⟨group, ranks.toList⟩

-- Keep the exact input, including whitespace and omitted optional fields, in
-- one quoted comment. No path or caller-supplied source is interpolated.
private def certificate (raw : String) (t : Collectives.Trace) : String :=
  let valid := accept t
  let lines := [
    "import Collectives", "-- input " ++ (Json.str raw).compress,
    "open Collectives", "namespace Replay",
    "set_option maxHeartbeats 8000000", "set_option maxRecDepth 16384",
    "def capture : Trace := " ++ (reprStr t).replace "\n" " ",
    s!"theorem verdict : accept capture = {valid} := by decide +kernel",
    "#print axioms verdict"]
  let guarantees := [
    "theorem semantics : Verified capture := accepted_semantics verdict",
    "#print axioms semantics",
    "theorem routing {k j : Nat} (hk : k < capture.rounds) (hj : j < capture.group.length)",
    "    (mode : let op := ((capture.eventsAt k).headD default).op",
    "            op = .allToAll ∨ op = .sendRecv) :",
    "    let es := capture.eventsAt k",
    "    (es.getD j default).output = (List.range es.length).flatMap fun i =>",
    "      let a := es.getD i default",
    "      block a.input a.send j := accepted_output verdict hk hj mode",
    "#print axioms routing"]
  let evidence := if valid then guarantees else [
    "theorem failure : firstFailure capture = " ++
      (reprStr (firstFailure t)).replace "\n" " " ++ " := by decide +kernel",
    "#print axioms failure"]
  String.intercalate "\n" (lines ++ evidence ++ ["end Replay", ""])

private def report (t : Collectives.Trace) : IO UInt32 := do
  match firstFailure t with
  | some c =>
    IO.println (Json.mkObj [("valid",false),("round",toJson c.round),
      ("slot",toJson c.slot),("peer",toJson c.peer),("reason",toJson c.reason)]).compress
    return 1
  | none =>
    IO.println (Json.mkObj [("valid",true),("rounds",toJson t.rounds),("group",toJson t.group)]).compress
    return 0

def main (args : List String) : IO UInt32 := do
  let usage := "collectives [--emit-lean] FILE.json"
  if args == ["--help"] then IO.println usage; return 0
  let emit := args.head? == some "--emit-lean"
  let [path] := if emit then args.drop 1 else args | IO.eprintln usage; return 2
  try
    let raw ← readCapture path
    match decode raw with
    | .error e => IO.eprintln e; return 2
    | .ok t =>
      if emit then
        if t.group.length > 8 || t.ranks.length > 8 ||
            t.ranks.any (fun r => r.events.length > 16 ||
              r.events.any (fun e => e.input.length > 64 || e.output.length > 64)) then
          IO.eprintln "exceeds replay limits"
          return 2
        IO.print (certificate raw t)
        return 0
      report t
  catch e =>
    IO.eprintln (toString e)
    return 2
