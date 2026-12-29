import Std

/-! A single ordered process group. All offsets and counts are scalar elements. -/
namespace Collectives

inductive Op where
  | allReduce | allGather | reduceScatter | allToAll | broadcast | sendRecv
  deriving DecidableEq, Inhabited, Repr

inductive DType where
  | int32 | int64
  deriving DecidableEq, Inhabited, Repr

structure Event where
  op : Op
  dtype : DType
  input : List Int
  output : List Int
  send : List Nat
  recv : List Nat
  root : Option Nat
  deriving Inhabited, Repr

structure Rank where
  rank : Nat
  events : List Event
  deriving Inhabited, Repr

structure Trace where
  group : List Nat
  ranks : List Rank
  deriving Repr

structure Check where
  round : Nat
  slot : Nat
  reason : String
  ok : Bool
  peer : Option Nat := none

def passes (cs : List Check) := cs.all Check.ok

def offset (ns : List Nat) (i : Nat) := (ns.take i).sum
def block (xs : List Int) (ns : List Nat) (i : Nat) :=
  (xs.drop (offset ns i)).take (ns.getD i 0)

def wire (k i j : Nat) (a b : Event) : List Check :=
  [⟨k, i, "send/recv count", a.send.getD j 0 == b.recv.getD i 0, some j⟩,
   ⟨k, i, "wire data", block a.input a.send j == block b.output b.recv i, some j⟩]

def sparse (ns : List Nat) (i : Nat) : Bool :=
  ns.getD i 0 == 0 && (ns.filter (· != 0)).length == 1

def exchange (es : List Event) (k i : Nat) (e : Event) : List Check :=
  [⟨k, i, "send shape", e.send.length == es.length && e.send.sum == e.input.length, none⟩,
   ⟨k, i, "recv shape", e.recv.length == es.length && e.recv.sum == e.output.length, none⟩,
   ⟨k, i, "send_recv peers", e.op != .sendRecv || (sparse e.send i && sparse e.recv i), none⟩] ++
  (List.range es.length).flatMap fun j => wire k i j e (es.getD j default)

def reduced (es : List Event) (start count : Nat) : List Int :=
  (List.range count).map fun j => (es.map fun e => e.input.getD (start + j) 0).sum

def expected (g : List Nat) (es : List Event) (i : Nat) (e : Event) : List Int :=
  match e.op with
  | .allReduce => reduced es 0 e.input.length
  | .allGather => es.flatMap Event.input
  | .reduceScatter => reduced es (i * e.output.length) e.output.length
  | .broadcast => (es.getD (g.idxOf (e.root.getD 0)) default).input
  | _ => []

def fits (dtype : DType) (x : Int) :=
  let bound : Int := match dtype with
    | .int32 => 2147483648
    | .int64 => 9223372036854775808
  decide (-bound ≤ x ∧ x < bound)

def rowChecks (g : List Nat) (es : List Event) (k i : Nat) : List Check :=
  let e := es.getD i default
  let ref := es.headD default
  [⟨k, i, "operation order", e.op == ref.op, none⟩,
   ⟨k, i, "dtype", e.dtype == ref.dtype, none⟩,
   ⟨k, i, "out of range", (e.input ++ e.output).all (fits e.dtype), none⟩,
   ⟨k, i, "broadcast root", if e.op == .broadcast then
       e.root == ref.root && e.root.any (g.contains ·) else e.root.isNone, none⟩] ++
  if e.op == .allToAll || e.op == .sendRecv then exchange es k i e
  else
    [⟨k, i, "unexpected splits", e.send.isEmpty && e.recv.isEmpty, none⟩,
     ⟨k, i, "input count", e.input.length == ref.input.length, none⟩,
     ⟨k, i, "scatter count", e.op != .reduceScatter ||
        e.input.length == e.output.length * es.length, none⟩,
     ⟨k, i, "result", e.output == expected g es i e, none⟩]

def Trace.rounds (t : Trace) := (t.ranks.headD default).events.length
def Trace.eventsAt (t : Trace) (k : Nat) :=
  t.ranks.map (fun r => r.events.getD k default)

def checks (t : Trace) : List Check :=
  [⟨0, 0, "group", !t.group.isEmpty && t.group.Nodup && t.ranks.map Rank.rank == t.group, none⟩,
   ⟨0, 0, "round count", t.rounds != 0 && t.ranks.all (·.events.length == t.rounds), none⟩] ++
  (List.range t.rounds).flatMap fun k =>
    (List.range t.group.length).flatMap fun i => rowChecks t.group (t.eventsAt k) k i

def accept (t : Trace) := passes (checks t)

theorem passes_append {as bs : List Check} :
    passes (as ++ bs) = true ↔ passes as = true ∧ passes bs = true := by
  simp [passes]

theorem passes_range {n : Nat} {f : Nat → List Check} :
    passes ((List.range n).flatMap f) = true ↔ ∀ i < n, passes (f i) = true := by
  simp only [passes, List.all_flatMap, List.all_eq_true, List.mem_range]

theorem participation {t : Trace} (h : accept t = true) :
    t.group.Nodup ∧ t.ranks.map Rank.rank = t.group ∧
    ∀ r ∈ t.ranks, r.events.length = t.rounds := by
  unfold accept checks at h
  have p := (passes_append.mp h).1
  simp [passes] at p
  exact ⟨p.1.1.2, p.1.2, p.2.2⟩

theorem row_passes {t : Trace} {k i : Nat} (h : accept t = true)
    (hk : k < t.rounds) (hi : i < t.group.length) :
    passes (rowChecks t.group (t.eventsAt k) k i) = true := by
  unfold accept checks at h
  exact passes_range.mp (passes_range.mp (passes_append.mp h).2 k hk) i hi

theorem result_eq {g : List Nat} {es : List Event} {k i : Nat}
    (h : passes (rowChecks g es k i) = true)
    (mode : ((es.getD i default).op == .allToAll ||
      (es.getD i default).op == .sendRecv) = false) :
    (es.getD i default).output = expected g es i (es.getD i default) := by
  unfold rowChecks at h
  have p := (passes_append.mp h).2
  simp only [mode, Bool.false_eq_true, ite_false] at p
  simp [passes] at p
  exact p.2.2.2

theorem offset_valid {xs : List Int} {ns : List Nat} {i j : Nat}
    (h : ns.sum = xs.length) (hi : i < ns.length) (hj : j < ns.getD i 0) :
    offset ns i + j < xs.length := by
  have hs := congrArg List.sum (List.take_append_drop i ns)
  rw [List.sum_append, List.drop_eq_getElem_cons hi, List.sum_cons, h] at hs
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] at hj
  change j < ns[i] at hj
  unfold offset
  omega

/-- Every claimed element of a directed transfer exists in both buffers,
and the receiver stores exactly the value sent at that position. -/
theorem transfer {es : List Event} {k i j u : Nat} {a : Event}
    (ha : passes (exchange es k i a) = true)
    (hj : j < es.length) (hu : u < a.send.getD j 0) :
    ∃ x, a.input[offset a.send j + u]? = some x ∧
      (es.getD j default).output[offset (es.getD j default).recv i + u]? = some x := by
  unfold exchange at ha
  have shape := (passes_append.mp ha).1
  have w := passes_range.mp (passes_append.mp ha).2 j hj
  simp only [passes, wire, List.all_cons, List.all_nil, Bool.and_eq_true, beq_iff_eq, and_true] at w
  simp [passes] at shape
  have valid := offset_valid shape.1.2 (shape.1.1.symm ▸ hj) hu
  have hr : u < (es.getD j default).recv.getD i 0 := w.1 ▸ hu
  have move := congrArg (·[u]?) w.2
  simp only [block, List.getElem?_take, List.getElem?_drop, hu, hr, ite_true] at move
  exact ⟨_, List.getElem?_eq_getElem valid, move.symm.trans (List.getElem?_eq_getElem valid)⟩

theorem accepted_transfer {t : Trace} {k i j u : Nat} (h : accept t = true)
    (hk : k < t.rounds) (hi : i < t.group.length) (hj : j < t.group.length)
    (mode : let a := (t.eventsAt k).getD i default
            (a.op == .allToAll || a.op == .sendRecv) = true)
    (hu : u < ((t.eventsAt k).getD i default).send.getD j 0) :
    let a := (t.eventsAt k).getD i default
    let b := (t.eventsAt k).getD j default
    ∃ x, a.input[offset a.send j + u]? = some x ∧ b.output[offset b.recv i + u]? = some x := by
  have hr := row_passes h hk hi
  unfold rowChecks at hr
  have p := (passes_append.mp hr).2
  simp only [mode, ite_true] at p
  have len : (t.eventsAt k).length = t.group.length := by
    rw [Trace.eventsAt, List.length_map, ← (participation h).2.1, List.length_map]
  exact transfer p (len.symm ▸ hj) hu

theorem reduce_element {es : List Event} {start count j : Nat} (hj : j < count) :
    (reduced es start count)[j]? =
      some ((es.map fun e => e.input.getD (start + j) 0).sum) := by
  simp [reduced, hj]

/-- Contiguous split vectors covering the buffer partition it exactly, even
with repeated offsets from zero counts. -/
theorem reassemble {ns : List Nat} {xs : List Int} (h : ns.sum = xs.length) :
    (List.range ns.length).flatMap (block xs ns) = xs := by
  induction ns generalizing xs with
  | nil =>
    have e : xs = [] := List.eq_nil_of_length_eq_zero h.symm
    simp [e]
  | cons n ns ih =>
    have hs : ns.sum = (xs.drop n).length := by
      rw [List.sum_cons] at h
      rw [List.length_drop]
      omega
    rw [List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
    have step : (fun i => block xs (n :: ns) (i + 1)) = block (xs.drop n) ns := by
      funext i
      simp [block, offset]
    rw [step, ih hs]
    simp [block, offset]

theorem agreement {t : Trace} {k i : Nat} (h : accept t = true)
    (hk : k < t.rounds) (hi : i < t.group.length) :
    let es := t.eventsAt k
    (es.getD i default).op = (es.headD default).op ∧
    (es.getD i default).dtype = (es.headD default).dtype := by
  have r := row_passes h hk hi
  unfold rowChecks at r
  have p := (passes_append.mp r).1
  simp only [passes, List.all_cons, Bool.and_eq_true, beq_iff_eq] at p
  exact ⟨p.1, p.2.1⟩

/-- A receiver contains precisely the source-major concatenation, with
neither gaps nor trailing data. The source buffers determine every output. -/
theorem accepted_output {t : Trace} {k j : Nat} (h : accept t = true)
    (hk : k < t.rounds) (hj : j < t.group.length)
    (mode : let op := ((t.eventsAt k).headD default).op
            op = .allToAll ∨ op = .sendRecv) :
    let es := t.eventsAt k
    (es.getD j default).output = (List.range es.length).flatMap fun i =>
      let a := es.getD i default
      block a.input a.send j := by
  let es := t.eventsAt k
  have len : es.length = t.group.length := by
    rw [show es = t.eventsAt k from rfl, Trace.eventsAt, List.length_map,
        ← (participation h).2.1, List.length_map]
  have ex : ∀ i < t.group.length, passes (exchange es k i (es.getD i default)) = true := by
    intro i hi
    have r := row_passes h hk hi
    unfold rowChecks at r
    have p := (passes_append.mp r).2
    have m := (agreement h hk hi).1
    have ok : (((t.eventsAt k).getD i default).op == .allToAll ||
        ((t.eventsAt k).getD i default).op == .sendRecv) = true := by
      rw [m, Bool.or_eq_true, beq_iff_eq, beq_iff_eq]
      exact mode
    simp only [ok, ite_true] at p
    exact p
  have shape := ex j hj
  unfold exchange at shape
  have spec := (passes_append.mp shape).1
  simp only [passes, List.all_cons, Bool.and_eq_true, beq_iff_eq] at spec
  have recov := reassemble spec.2.1.2
  rw [spec.2.1.1] at recov
  refine recov.symm.trans ?_
  rw [List.flatMap_def, List.flatMap_def]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro i hi
  have q := ex i (len ▸ List.mem_range.mp hi)
  unfold exchange at q
  have w := passes_range.mp (passes_append.mp q).2 j (len.symm ▸ hj)
  simp only [passes, wire, List.all_cons, List.all_nil, Bool.and_eq_true, beq_iff_eq, and_true] at w
  exact w.2.symm

theorem accepted_regular {t : Trace} {k i : Nat} (h : accept t = true)
    (hk : k < t.rounds) (hi : i < t.group.length)
    (mode : let op := ((t.eventsAt k).headD default).op
            op ≠ .allToAll ∧ op ≠ .sendRecv) :
    let es := t.eventsAt k
    let a := es.getD i default
    a.output = expected t.group es i a := by
  apply result_eq (row_passes h hk hi)
  rw [(agreement h hk hi).1]
  simpa using mode

end Collectives
