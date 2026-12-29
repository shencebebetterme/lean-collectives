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
  deriving DecidableEq, Repr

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

-- Avoid traversing each source list from its head for every output element.
-- The compiler may substitute this array implementation only by the equality
-- below. Kernel replay keeps the list definition.
private def reducedArray (es : List Event) (start count : Nat) : List Int :=
  let inputs := es.map (fun e => e.input.toArray)
  (List.range count).map fun j => (inputs.map fun xs => xs.getD (start + j) 0).sum

@[csimp] private theorem reduced_eq : @reduced = @reducedArray := by
  funext es start count
  simp [reduced, reducedArray, Function.comp_def, Array.getD_eq_getD_getElem?,
    List.getD_eq_getElem?_getD]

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

def firstFailure (t : Trace) := (checks t).find? (!·.ok)

/-- The CLI decides by the first failing check. Replay decides by the conjunction. -/
theorem no_failure_iff (t : Trace) : firstFailure t = none ↔ accept t = true := by
  simp [firstFailure, List.find?_eq_none, accept, passes, List.all_eq_true]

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

private theorem event_count {t : Trace} {k : Nat} (h : accept t = true) :
    (t.eventsAt k).length = t.group.length := by
  rw [Trace.eventsAt, List.length_map, ← (participation h).2.1, List.length_map]

private theorem exchange_row {t : Trace} {k i : Nat} (h : accept t = true)
    (hk : k < t.rounds) (hi : i < t.group.length)
    (mode : let op := ((t.eventsAt k).headD default).op
            op = .allToAll ∨ op = .sendRecv) :
    let es := t.eventsAt k
    passes (exchange es k i (es.getD i default)) = true := by
  have r := row_passes h hk hi
  unfold rowChecks at r
  have p := (passes_append.mp r).2
  have ok : (((t.eventsAt k).getD i default).op == .allToAll ||
      ((t.eventsAt k).getD i default).op == .sendRecv) = true := by
    rw [(agreement h hk hi).1, Bool.or_eq_true, beq_iff_eq, beq_iff_eq]
    exact mode
  simp only [ok, ite_true] at p
  exact p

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
  have len : es.length = t.group.length := event_count h
  have shape := exchange_row h hk hj mode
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
  have q := exchange_row h hk (len ▸ List.mem_range.mp hi) mode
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

/-! ### Declarative guarantees for complete captures

The executable checker uses total list lookups. These statements require actual
observations, a real root, and complete columns of summands. They also cover
the whole receiver buffer, even when there is no positive transfer. -/

/-- Every output position has one summand per source, in group order. -/
def Sums (es : List Event) (base : Nat) (ys : List Int) : Prop :=
  ∀ j < ys.length, ∃ values : List Int,
    es.map (fun e => e.input[base + j]?) = values.map some ∧
    ys[j]? = some values.sum

def Plain (es : List Event) (a : Event) : Prop :=
  a.send = [] ∧ a.recv = [] ∧ a.input.length = (es.headD default).input.length

def ExchangeSpec (es : List Event) (i : Nat) (a : Event) : Prop :=
  a.send.length = es.length ∧ a.recv.length = es.length ∧
  a.send.sum = a.input.length ∧ a.recv.sum = a.output.length ∧
  (∀ j < es.length, a.send[j]? = (es.getD j default).recv[i]?) ∧
  a.output = (List.range es.length).flatMap fun j =>
    let sender := es.getD j default
    block sender.input sender.send i

def OnePeer (ns : List Nat) (i : Nat) : Prop :=
  ns[i]? = some 0 ∧ (ns.filter (· != 0)).length = 1

def SlotSpec (g : List Nat) (es : List Event) (i : Nat) : Prop :=
  let a := es.getD i default
  let ref := es.headD default
  a.op = ref.op ∧ a.dtype = ref.dtype ∧
  (∀ x ∈ a.input ++ a.output, fits a.dtype x = true) ∧
  (a.op ≠ .broadcast → a.root = none) ∧
  match a.op with
  | .allReduce => Plain es a ∧ a.output.length = a.input.length ∧ Sums es 0 a.output
  | .allGather => Plain es a ∧ a.output = es.flatMap Event.input
  | .reduceScatter => Plain es a ∧ a.input.length = a.output.length * es.length ∧
      Sums es (i * a.output.length) a.output
  | .broadcast => Plain es a ∧ ∃ (id j : Nat) (source : Event),
      a.root = some id ∧ ref.root = some id ∧
      g[j]? = some id ∧ es[j]? = some source ∧ a.output = source.input
  | .allToAll => ExchangeSpec es i a
  | .sendRecv => ExchangeSpec es i a ∧ OnePeer a.send i ∧ OnePeer a.recv i

/-- A nonempty rectangular trace. Every specified slot exists in the rank
observations, so none of the per-operation guarantees use a dummy event. -/
def Verified (t : Trace) : Prop :=
  0 < t.group.length ∧ 0 < t.rounds ∧ t.group.Nodup ∧
  t.ranks.map Rank.rank = t.group ∧
  (∀ r ∈ t.ranks, r.events.length = t.rounds) ∧
  ∀ k < t.rounds, ∀ i < t.group.length,
    (t.ranks[i]?.bind (fun r => r.events[k]?)) = some ((t.eventsAt k).getD i default) ∧
    SlotSpec t.group (t.eventsAt k) i

private theorem full_sums {es : List Event} {base count : Nat} {ys : List Int}
    (eq : ys = reduced es base count)
    (width : ∀ e ∈ es, base + count ≤ e.input.length) : Sums es base ys := by
  subst ys
  intro j hj
  have bound : j < count := by simpa [reduced] using hj
  refine ⟨es.map fun e => e.input.getD (base + j) 0, ?_, reduce_element bound⟩
  rw [List.map_map]
  apply List.map_congr_left
  intro e he
  have h := width e he
  have pos : base + j < e.input.length := by omega
  simp [List.getD_eq_getElem?_getD, pos]

private theorem plain_data {t : Trace} {k i : Nat} (h : accept t = true)
    (hk : k < t.rounds) (hi : i < t.group.length)
    (mode : let op := ((t.eventsAt k).headD default).op
            op ≠ .allToAll ∧ op ≠ .sendRecv) :
    let es := t.eventsAt k
    let a := es.getD i default
    Plain es a ∧ (a.op = .reduceScatter → a.input.length = a.output.length * es.length) := by
  have r := row_passes h hk hi
  unfold rowChecks at r
  have p := (passes_append.mp r).2
  have m : (((t.eventsAt k).getD i default).op == .allToAll ||
      ((t.eventsAt k).getD i default).op == .sendRecv) = false := by
    rw [(agreement h hk hi).1]
    simpa using mode
  simp only [m, Bool.false_eq_true, ite_false] at p
  simp only [passes, List.all_cons, List.all_nil, Bool.and_eq_true, beq_iff_eq,
    Bool.or_eq_true, bne_iff_ne, List.isEmpty_iff, and_true] at p
  exact ⟨⟨p.1.1, p.1.2, p.2.1⟩, fun he => p.2.2.1.resolve_left (fun hn => hn he)⟩

private theorem plain_width {t : Trace} {k i : Nat} (h : accept t = true)
    (hk : k < t.rounds) (hi : i < t.group.length)
    (mode : let op := ((t.eventsAt k).headD default).op
            op ≠ .allToAll ∧ op ≠ .sendRecv) :
    let es := t.eventsAt k
    ∀ e ∈ es, e.input.length = (es.getD i default).input.length := by
  intro es e he
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp he
  have hj' : j < t.group.length := event_count (k := k) h ▸ hj
  have eq := (plain_data h hk hj' mode).1.2.2.trans (plain_data h hk hi mode).1.2.2.symm
  simpa [es, List.getD_eq_getElem?_getD, show j < (t.eventsAt k).length from hj] using eq

private theorem one_peer {ns : List Nat} {i : Nat} (hi : i < ns.length)
    (h : sparse ns i = true) : OnePeer ns i := by
  simpa [sparse, OnePeer, List.getD_eq_getElem?_getD, hi] using h

private theorem same_count {ns ms : List Nat} {j i : Nat}
    (sj : j < ns.length) (ri : i < ms.length) (w : ns.getD j 0 = ms.getD i 0) :
    ns[j]? = ms[i]? := by
  simpa [List.getD_eq_getElem?_getD, sj, ri] using w

private theorem exchange_spec {t : Trace} {k i : Nat} (h : accept t = true)
    (hk : k < t.rounds) (hi : i < t.group.length)
    (mode : let op := ((t.eventsAt k).headD default).op
            op = .allToAll ∨ op = .sendRecv) :
    let es := t.eventsAt k
    let a := es.getD i default
    ExchangeSpec es i a ∧ (a.op = .sendRecv → OnePeer a.send i ∧ OnePeer a.recv i) := by
  let es := t.eventsAt k
  have len : es.length = t.group.length := event_count h
  have pos : i < es.length := len.symm ▸ hi
  have row := exchange_row h hk hi mode
  unfold exchange at row
  have shape := (passes_append.mp row).1
  simp only [passes, List.all_cons, List.all_nil, Bool.and_eq_true, beq_iff_eq,
    Bool.or_eq_true, bne_iff_ne, and_true] at shape
  refine ⟨⟨shape.1.1, shape.2.1.1, shape.1.2, shape.2.1.2, ?_,
    accepted_output h hk hi mode⟩, ?_⟩
  · intro j hj
    have w := passes_range.mp (passes_append.mp row).2 j hj
    simp only [passes, wire, List.all_cons, List.all_nil, Bool.and_eq_true, beq_iff_eq,
      and_true] at w
    have dst := exchange_row h hk (len ▸ hj) mode
    unfold exchange at dst
    have sh := (passes_append.mp dst).1
    simp only [passes, List.all_cons, Bool.and_eq_true, beq_iff_eq] at sh
    have sj : j < (es.getD i default).send.length := shape.1.1.symm ▸ hj
    have ri : i < (es.getD j default).recv.length := sh.2.1.1.symm ▸ pos
    change (es.getD i default).send[j]? = (es.getD j default).recv[i]?
    exact same_count sj ri w.1
  · intro he
    have peers := shape.2.2.resolve_left (fun hn => hn he)
    exact ⟨one_peer (shape.1.1.symm ▸ pos) peers.1, one_peer (shape.2.1.1.symm ▸ pos) peers.2⟩

theorem accepted_slot {t : Trace} {k i : Nat} (h : accept t = true)
    (hk : k < t.rounds) (hi : i < t.group.length) :
    SlotSpec t.group (t.eventsAt k) i := by
  let es := t.eventsAt k
  let a := es.getD i default
  have agree : a.op = (es.headD default).op ∧ a.dtype = (es.headD default).dtype :=
    agreement h hk hi
  have row := row_passes h hk hi
  unfold rowChecks at row
  have common := (passes_append.mp row).1
  simp only [passes, List.all_cons, List.all_nil, Bool.and_eq_true, beq_iff_eq,
    List.all_eq_true, and_true] at common
  have reg {op : Op} (m : a.op = op) (h₁ : op ≠ .allToAll) (h₂ : op ≠ .sendRecv) :
      (es.headD default).op ≠ .allToAll ∧ (es.headD default).op ≠ .sendRecv := by
    rw [← agree.1, m]
    exact ⟨h₁, h₂⟩
  have pos : i < es.length := (event_count (k := k) h).symm ▸ hi
  refine ⟨agree.1, agree.2, common.2.2.1, ?_, ?_⟩
  · intro hroot
    have root := common.2.2.2
    simpa only [hroot, ite_false, Option.isNone_iff_eq_none] using root
  · cases hm : ((t.eventsAt k).getD i default).op with
    | allReduce =>
      have m := reg hm (by decide) (by decide)
      have eq := accepted_regular h hk hi m
      simp only [expected, hm] at eq
      refine ⟨(plain_data h hk hi m).1, ?_, full_sums eq ?_⟩
      · simpa [reduced] using congrArg List.length eq
      · intro e he
        rw [plain_width h hk hi m e he, Nat.zero_add]
        exact Nat.le_refl _
    | allGather =>
      have m := reg hm (by decide) (by decide)
      have eq := accepted_regular h hk hi m
      exact ⟨(plain_data h hk hi m).1, by simpa only [expected, hm] using eq⟩
    | reduceScatter =>
      have m := reg hm (by decide) (by decide)
      have eq := accepted_regular h hk hi m
      simp only [expected, hm] at eq
      have data := plain_data h hk hi m
      have chunks := data.2 hm
      refine ⟨data.1, chunks, full_sums eq ?_⟩
      intro e he
      rw [plain_width h hk hi m e he, chunks, Nat.mul_comm _ (t.eventsAt k).length,
        ← Nat.succ_mul]
      exact Nat.mul_le_mul_right _ pos
    | broadcast =>
      have m := reg hm (by decide) (by decide)
      have eq := accepted_regular h hk hi m
      have root := common.2.2.2
      simp only [hm, ite_true, Bool.and_eq_true, beq_iff_eq, Option.any_eq_true,
        List.contains_iff_mem] at root
      obtain ⟨same, id, actual, mem⟩ := root
      have p := List.idxOf_lt_length_iff.mpr mem
      have p' : t.group.idxOf id < (t.eventsAt k).length := (event_count h).symm ▸ p
      refine ⟨(plain_data h hk hi m).1, id, _, (t.eventsAt k)[t.group.idxOf id],
        actual, same.symm.trans actual, ?_, List.getElem?_eq_getElem p', ?_⟩
      · exact (List.getElem?_eq_getElem p).trans (congrArg some (List.getElem_idxOf p))
      · simp only [expected, hm, actual, Option.getD_some] at eq
        simpa [List.getD_eq_getElem?_getD, p'] using eq
    | allToAll =>
      exact (exchange_spec h hk hi (.inl (agree.1.symm.trans hm))).1
    | sendRecv =>
      have ex := exchange_spec h hk hi (.inr (agree.1.symm.trans hm))
      exact ⟨ex.1, ex.2 hm⟩

/-- No mode, shape or value hypotheses are required beyond checker acceptance. -/
theorem accepted_semantics {t : Trace} (h : accept t = true) : Verified t := by
  have part := participation h
  have ok := h
  unfold accept checks at ok
  have p := (passes_append.mp ok).1
  simp [passes] at p
  refine ⟨List.length_pos_iff.mpr p.1.1.1, Nat.pos_of_ne_zero p.2.1, part.1, part.2.1,
    part.2.2, ?_⟩
  intro k hk i hi
  have ri : i < t.ranks.length := by simpa [← part.2.1] using hi
  have rk : k < t.ranks[i].events.length := by rw [part.2.2 _ (List.getElem_mem ri)]; exact hk
  refine ⟨?_, accepted_slot h hk hi⟩
  simp [Trace.eventsAt, List.getD_eq_getElem?_getD, ri, rk]

end Collectives
