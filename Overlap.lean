import Collectives

/-!
## Overlapping process groups

A key identifies a collective by creation-order group ID and that group's
local round. The ideal machine runs ordinary host code and nonblocking posts
eagerly. A wait can be passed only after the corresponding collective
completes. A collective can complete when every member can reach its post.
There is no network timing, storage reuse, implicit group synchronization,
stream dependency or extra ordering between independent outstanding handles.
-/

namespace Collectives.Overlap

abbrev Key := Nat × Nat

inductive Atom where
  | post (key : Key)
  | wait (key : Key)
  deriving DecidableEq, Repr

/-- One finite sequential program per global rank. -/
structure Machine where
  calls : List Key
  members : Key → List Nat
  code : List (List Atom)

/-- All earlier waits have been satisfied at a concrete issue site. -/
def Reaches (done : List Key) (k : Key) (p : List Atom) : Prop :=
  ∃ before after, p = before ++ .post k :: after ∧
    ∀ q, Atom.wait q ∈ before → q ∈ done

/-- A new collective can complete, with an actual post by every member. -/
def Enabled (m : Machine) (done : List Key) (k : Key) : Prop :=
  k ∈ m.calls ∧ k ∉ done ∧
    ∀ r ∈ m.members k, ∃ p, m.code[r]? = some p ∧ Reaches done k p

def Finished (m : Machine) (done : List Key) : Prop := m.calls ⊆ done

/-- Every unfinished set admits a next completion, even when some previously
finished operations were chosen in another order. -/
def Progress (m : Machine) : Prop :=
  ∀ done, ¬Finished m done → ∃ k, Enabled m done k

/-- A legal run, with the most recent completion at the head of the list. -/
inductive Run (m : Machine) : List Key → List Key → Prop
  | stop (done) : Run m done done
  | more {done k final} : Enabled m done k → Run m (k :: done) final → Run m done final

def Feasible (m : Machine) : Prop :=
  ∃ done, Run m [] done ∧ Finished m done

/-- Interpreter for a single rank. Scan only as far as the first unsatisfied
wait. The independent `Reaches` relation uses a prefix decomposition. -/
def canPost (done : List Key) (k : Key) : List Atom → Bool
  | [] => false
  | .post q :: p => k == q || canPost done k p
  | .wait q :: p => done.contains q && canPost done k p

theorem canPost_iff (d : List Key) (k : Key) (p : List Atom) :
    canPost d k p = true ↔ Reaches d k p := by
  induction p with
  | nil => simp [Reaches, canPost]
  | cons a p ih =>
    cases a with
    | post q =>
      simp only [canPost, Bool.or_eq_true, beq_iff_eq, ih]
      constructor
      · rintro (rfl | ⟨b, t, rfl, hb⟩)
        · exact ⟨[], p, rfl, by simp⟩
        · exact ⟨.post q :: b, t, rfl, by simpa using hb⟩
      · rintro ⟨_ | ⟨a, b⟩, t, eq, hb⟩
        · simp at eq
          exact .inl eq.1.symm
        · simp only [List.cons_append, List.cons.injEq] at eq
          exact .inr ⟨b, t, eq.2, fun w hw => hb w (List.mem_cons_of_mem _ hw)⟩
    | wait q =>
      simp only [canPost, Bool.and_eq_true, List.contains_iff_mem, ih]
      constructor
      · rintro ⟨hq, b, t, rfl, hb⟩
        refine ⟨.wait q :: b, t, rfl, ?_⟩
        intro w hw
        have : w = q ∨ Atom.wait w ∈ b := by simpa using hw
        exact this.elim (fun h => h.symm ▸ hq) (hb w)
      · rintro ⟨_ | ⟨a, b⟩, t, eq, hb⟩
        · simp at eq
        · simp only [List.cons_append, List.cons.injEq] at eq
          rw [← eq.1] at hb
          exact ⟨hb q (by simp), b, t, eq.2, fun w hw => hb w (List.mem_cons_of_mem _ hw)⟩

def available (m : Machine) (done : List Key) (k : Key) : Bool :=
  !done.contains k && (m.members k).all fun r => m.code[r]?.any (canPost done k)

def choose (m : Machine) (done : List Key) := m.calls.find? (available m done)

theorem available_iff {m : Machine} {d : List Key} {k : Key} (hk : k ∈ m.calls) :
    available m d k = true ↔ Enabled m d k := by
  simp [available, Enabled, hk, List.all_eq_true, Option.any_eq_true, canPost_iff]

theorem choose_some {m : Machine} {d : List Key} {k : Key}
    (h : choose m d = some k) : Enabled m d k :=
  (available_iff (List.mem_of_find?_eq_some h)).mp (List.find?_some h)

theorem choose_none {m : Machine} {d : List Key} :
    choose m d = none ↔ ¬∃ k, Enabled m d k := by
  rw [choose, List.find?_eq_none]
  exact ⟨fun h ⟨_, e⟩ => h _ e.1 ((available_iff e.1).mpr e),
    fun h k hk a => h ⟨k, (available_iff hk).mp a⟩⟩

def close (m : Machine) (d : List Key) : Nat → List Key
  | 0 => d
  | n+1 => match choose m d with
    | none => d
    | some k => close m (k :: d) n

def schedule (m : Machine) := (close m [] m.calls.length).reverse

def succeeds (m : Machine) := m.calls.all (schedule m).contains

theorem run_close (m : Machine) (d : List Key) (fuel : Nat) :
    Run m d (close m d fuel) := by
  induction fuel generalizing d with
  | zero => exact .stop d
  | succ n ih =>
    rw [close]
    split
    · exact .stop d
    · next he => exact .more (choose_some he) (ih _)

/-- Passing earlier waits is monotone in the set of completed calls.
A call that has not itself completed retains its eligibility. -/
theorem Enabled.mono {m : Machine} {d e : List Key} {k : Key}
    (h : Enabled m d k) (he : d ⊆ e) (fresh : k ∉ e) : Enabled m e k := by
  refine ⟨h.1, fresh, ?_⟩
  intro r hr
  obtain ⟨p, hp, b, t, eq, hb⟩ := h.2.2 r hr
  exact ⟨p, hp, b, t, eq, fun w hw => he (hb w hw)⟩

/-- Take the first completion in a known run that is missing from `d`. -/
theorem Run.first_missing {m : Machine} {start final d : List Key}
    (h : Run m start final) (hs : start ⊆ d) (hf : ¬final ⊆ d) :
    ∃ k, Enabled m d k := by
  induction h with
  | stop => exact False.elim (hf hs)
  | @more done k final hk _ ih =>
    by_cases hd : k ∈ d
    · exact ih (List.cons_subset.mpr ⟨hd, hs⟩) hf
    · exact ⟨k, hk.mono hs hd⟩

theorem Feasible.progress {m : Machine} (h : Feasible m) : Progress m := by
  obtain ⟨d, run, all⟩ := h
  intro atCut missing
  exact run.first_missing (by simp) (fun sub => missing (List.Subset.trans all sub))

private def pending (m : Machine) (d : List Key) := m.calls.filter (!d.contains ·)

private theorem decreases {m : Machine} {d : List Key} {k : Key} (h : Enabled m d k) :
    (pending m (k :: d)).length < (pending m d).length := by
  have eq : pending m (k :: d) = (pending m d).filter (· != k) := by
    rw [pending, pending, List.filter_filter]
    apply List.filter_congr
    intro x _
    apply Bool.eq_iff_iff.mpr
    simp
  rw [eq, List.length_filter_lt_length_iff_exists]
  exact ⟨k, List.mem_filter.mpr ⟨h.1, by simpa using h.2.1⟩, by simp⟩

private theorem exhausted (m : Machine) (d : List Key) (n : Nat)
    (fuel : (pending m d).length ≤ n) : choose m (close m d n) = none := by
  induction n generalizing d with
  | zero =>
    rw [close]
    cases he : choose m d with
    | none => rfl
    | some _ =>
      have lt := decreases (choose_some he)
      omega
  | succ n ih =>
    rw [close]
    split
    · next he => exact he
    · next he =>
      have lt := decreases (choose_some he)
      exact ih _ (by omega)

/-- The greedy prefix ends at a fixed point, even on failure. -/
theorem terminal (m : Machine) : ¬∃ k, Enabled m (schedule m) k := by
  rintro ⟨k, h⟩
  have none := choose_none.mp (exhausted m [] m.calls.length (List.length_filter_le _ _))
  exact none ⟨k, h.mono (List.reverse_subset.mpr (by simp)) (by simpa [schedule] using h.2.1)⟩

/-- The reported order contains exactly the calls that are reachable in any
execution. Changing the tie-break cannot rescue a call missing from it. -/
theorem mem_schedule (m : Machine) (k : Key) :
    k ∈ schedule m ↔ ∃ d, Run m [] d ∧ k ∈ d := by
  constructor
  · intro hk
    exact ⟨_, run_close m [] m.calls.length, List.mem_reverse.mp hk⟩
  · rintro ⟨d, run, hk⟩
    apply Classical.byContradiction
    intro miss
    exact terminal m (run.first_missing (by simp) (fun sub => miss (sub hk)))

/-- Any partial completion set can be extended to a finite execution, with at
most as many further completions as declared keys. -/
theorem Progress.extend {m : Machine} (h : Progress m) (d : List Key) :
    Run m d (close m d m.calls.length) ∧ Finished m (close m d m.calls.length) := by
  refine ⟨run_close _ _ _, ?_⟩
  apply Classical.byContradiction
  exact fun miss => choose_none.mp (exhausted m d _ (List.length_filter_le _ _)) (h _ miss)

/-- Greedy search is both sound and complete in this monotone model. -/
theorem succeeds_iff (m : Machine) : succeeds m = true ↔ Feasible m := by
  have cover : succeeds m = true ↔ Finished m (close m [] m.calls.length) := by
    simp [succeeds, schedule, Finished, List.all_eq_true, List.subset_def]
  exact ⟨fun h => ⟨_, run_close m [] _, cover.mp h⟩,
    fun h => cover.mpr (h.progress.extend []).2⟩

def stalled (m : Machine) (d : List Key) : Bool :=
  !(m.calls.all d.contains) && (choose m d).isNone

theorem blocked {m : Machine} (d : List Key) (h : stalled m d = true) : ¬Feasible m := by
  have p : ¬Finished m d ∧ choose m d = none := by
    simpa [stalled, Finished, List.all_eq_true, List.subset_def] using h
  exact fun good => choose_none.mp p.2 (good.progress d p.1)

theorem Run.keys {m : Machine} {start final : List Key} (run : Run m start final)
    (hs : start ⊆ m.calls) (hn : start.Nodup) :
    final ⊆ m.calls ∧ final.Nodup := by
  induction run with
  | stop => exact ⟨hs, hn⟩
  | more h _ ih => exact ih (List.cons_subset.mpr ⟨h.1, hs⟩) (List.nodup_cons.mpr ⟨h.2.1, hn⟩)

/-- Both a particular executable order and an order-independent guarantee. -/
structure Completion (m : Machine) : Prop where
  execution : Run m [] (schedule m).reverse
  once : (schedule m).Nodup
  coverage : ∀ k, k ∈ schedule m ↔ k ∈ m.calls
  progress : Progress m

theorem Feasible.completion {m : Machine} (h : Feasible m) : Completion m := by
  obtain ⟨run, fin⟩ := h.progress.extend []
  obtain ⟨hs, hn⟩ := run.keys (by simp) (by simp)
  refine ⟨by simpa [schedule] using run, ?_, ?_, h.progress⟩
  · exact List.pairwise_reverse.mpr (List.Pairwise.imp (fun h => Ne.symm h) hn)
  intro k
  rw [schedule, List.mem_reverse]
  exact ⟨fun hk => hs hk, fun hk => fin hk⟩

theorem Completion.feasible {m : Machine} (h : Completion m) : Feasible m := by
  refine ⟨_, h.execution, ?_⟩
  intro k hk
  exact List.mem_reverse.mpr ((h.coverage k).mpr hk)

/-! ### Process-group and handle observations -/

inductive Kind where
  | sync
  | submit
  | wait
  | timeout (milliseconds : Nat)
  | retry
  deriving DecidableEq, Repr

abbrev Step := Kind × Key
abbrev Stream := List Step

/-- The group array follows process group creation order. Streams are indexed
by global rank. A single key binds each handle to a specific wire round. -/
structure Recording where
  groups : List Trace
  streams : List Stream
  deriving Repr

def Recording.calls (s : Recording) : List Key :=
  s.groups.zipIdx.flatMap fun (t, g) => (List.range t.rounds).map (g, ·)

def Recording.members (s : Recording) (k : Key) :=
  (s.groups[k.1]?.map Trace.group).getD []

theorem mem_calls {s : Recording} {g i : Nat} :
    (g, i) ∈ s.calls ↔ ∃ t, s.groups[g]? = some t ∧ i < t.rounds := by
  rw [Recording.calls, List.mem_flatMap]
  constructor
  · rintro ⟨⟨t, j⟩, ht, hi⟩
    obtain ⟨q, hq, eq⟩ := List.mem_map.mp hi
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact ⟨t, List.mem_zipIdx_iff_getElem?.mp ht, List.mem_range.mp hq⟩
  · rintro ⟨t, ht, hi⟩
    exact ⟨(t, g), List.mem_zipIdx_iff_getElem?.mpr ht,
      List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩⟩

def history (p : Stream) (k : Key) := (p.filter (·.2 == k)).map Prod.fst

/-- Exactly one submission, paired with its return. The only recovery admitted
is one finite, failed wait and its later successful retry on the same handle. -/
def Handles (p : Stream) : Prop :=
  ∀ a ∈ p, history p a.2 = [.sync] ∨ history p a.2 = [.submit, .wait] ∨
    ∃ ms, 0 < ms ∧ history p a.2 = [.submit, .timeout ms, .retry]

def linear (h : List Kind) : Bool :=
  match h with
  | [.sync] | [.submit, .wait] => true
  | [.submit, .timeout ms, .retry] => decide (0 < ms)
  | _ => false

private theorem linear_sound {h : List Kind} (ok : linear h = true) :
    h = [.sync] ∨ h = [.submit, .wait] ∨
      ∃ ms, 0 < ms ∧ h = [.submit, .timeout ms, .retry] := by
  unfold linear at ok
  split at ok
  · exact .inl rfl
  · exact .inr (.inl rfl)
  · exact .inr (.inr ⟨_, of_decide_eq_true ok, rfl⟩)
  · contradiction

def issued (p : Stream) (g : Nat) : List Nat :=
  p.filterMap fun (op, (group, round)) =>
    if group == g && (op == .submit || op == .sync) then some round else none

def required (t : Trace) (r : Nat) :=
  if r ∈ t.group then List.range t.rounds else []

def transportOK (s : Recording) :=
  !s.groups.isEmpty && s.groups.all Collectives.accept

def participantsOK (s : Recording) :=
  (s.groups.all fun t => t.group.all (fun i => decide (i < s.streams.length))) &&
  s.streams.zipIdx.all fun (p, r) => p.all fun a =>
    s.calls.contains a.2 && (s.members a.2).contains r

def handlesOK (s : Recording) :=
  s.streams.all fun p => p.all fun a => linear (history p a.2)

def orderOK (s : Recording) :=
  s.streams.zipIdx.all fun (p, r) => s.groups.zipIdx.all fun (t, g) =>
    issued p g == required t r

def localOK (s : Recording) :=
  transportOK s && participantsOK s && handlesOK s && orderOK s

/-- Rank-local discipline and the complete, per-operation v1 guarantees. -/
structure LocalSpec (s : Recording) : Prop where
  nonempty : s.groups ≠ []
  data : ∀ t ∈ s.groups, Verified t
  present : ∀ t ∈ s.groups, ∀ r ∈ t.group, r < s.streams.length
  members : ∀ r p, s.streams[r]? = some p → ∀ a ∈ p, a.2 ∈ s.calls ∧ r ∈ s.members a.2
  handles : ∀ p ∈ s.streams, Handles p
  fifo : ∀ r p, s.streams[r]? = some p → ∀ g t, s.groups[g]? = some t →
    issued p g = required t r

theorem local_sound {s : Recording} (h : localOK s = true) : LocalSpec s := by
  simp only [localOK, transportOK, participantsOK, handlesOK, orderOK, Bool.and_eq_true,
    List.all_eq_true, List.contains_iff_mem, beq_iff_eq, decide_eq_true_eq,
    Bool.not_eq_eq_eq_not, Bool.not_true, List.isEmpty_eq_false_iff] at h
  obtain ⟨⟨⟨⟨nonempty, wires⟩, present, members⟩, handles⟩, fifo⟩ := h
  refine ⟨nonempty, fun t ht => accepted_semantics (wires t ht), present, ?_, ?_, ?_⟩
  · intro r p hp
    exact members (p, r) (List.mem_zipIdx_iff_getElem?.mpr hp)
  · intro p hp a ha
    exact linear_sound (handles p hp a ha)
  · intro r p hp g t ht
    exact fifo (p, r) (List.mem_zipIdx_iff_getElem?.mpr hp) (t, g)
      (List.mem_zipIdx_iff_getElem?.mpr ht)

/-- Synchronous calls are post followed immediately by wait. In the requested
order each first wait is a hard gate. In the observed return order a timeout
leaves the handle pending. A retry waits for it in both interpretations,
which is redundant if it already completed. -/
def expand (strict : Bool) (step : Step) : List Atom :=
  let (kind, k) := step
  match kind with
  | .sync => [.post k, .wait k]
  | .submit => [.post k]
  | .wait | .retry => [.wait k]
  | .timeout _ => if strict then [.wait k] else []

def system (s : Recording) (strict : Bool) : Machine :=
  ⟨s.calls, s.members, s.streams.map (List.flatMap (expand strict))⟩

def requested (s : Recording) := system s true
def observed (s : Recording) := system s false

private theorem relax (d : List Key) (k : Key) (p : Stream)
    (h : canPost d k (p.flatMap (expand true)) = true) :
    canPost d k (p.flatMap (expand false)) = true := by
  induction p with
  | nil => exact h
  | cons a p ih =>
    obtain ⟨kind, key⟩ := a
    cases kind <;> simp [expand, canPost] at h ⊢
    · exact h.imp_right fun e => ⟨e.1, ih e.2⟩
    · exact h.imp_right ih
    · exact ⟨h.1, ih h.2⟩
    · exact ih h.2
    · exact ⟨h.1, ih h.2⟩

theorem Enabled.after_timeout {s : Recording} {d : List Key} {k : Key}
    (h : Enabled (requested s) d k) : Enabled (observed s) d k := by
  refine ⟨h.1, h.2.1, ?_⟩
  intro r hr
  obtain ⟨p, hp, reach⟩ := h.2.2 r hr
  simp only [requested, system, List.getElem?_map, Option.map_eq_some_iff] at hp
  obtain ⟨stream, hs, rfl⟩ := hp
  exact ⟨_, by simp only [observed, system, List.getElem?_map, hs, Option.map_some],
    (canPost_iff _ _ _).mp (relax d k stream ((canPost_iff _ _ _).mpr reach))⟩

theorem Feasible.after_timeout {s : Recording} (h : Feasible (requested s)) :
    Feasible (observed s) := by
  have prog : Progress (observed s) := by
    intro d miss
    obtain ⟨k, hk⟩ := h.progress d miss
    exact ⟨k, hk.after_timeout⟩
  exact ⟨_, prog.extend []⟩

inductive Fault where
  | transport | participants | handle | groupOrder | waitCycle
  deriving DecidableEq, Repr

def diagnose (s : Recording) : Option Fault :=
  if transportOK s then
    if participantsOK s then
      if handlesOK s then
        if orderOK s then
          if succeeds (requested s) then none else some .waitCycle
        else some .groupOrder
      else some .handle
    else some .participants
  else some .transport

def check (s : Recording) := (diagnose s).isNone

theorem check_iff (s : Recording) :
    check s = true ↔ localOK s = true ∧ succeeds (requested s) = true := by
  unfold check diagnose localOK
  repeat' first | split | solve | simp_all

structure Result (s : Recording) : Prop where
  records : LocalSpec s
  strict : Completion (requested s)
  returned : Completion (observed s)

/-- A single check implies all group semantics, exact handle discipline, and
an actual completion sequence plus progress under every choice of ready call. -/
theorem sound {s : Recording} (h : check s = true) : Result s := by
  obtain ⟨loc, ok⟩ := (check_iff s).mp h
  have req := (succeeds_iff _).mp ok
  exact ⟨local_sound loc, req.completion, req.after_timeout.completion⟩

private theorem cycle_facts {s : Recording} (h : diagnose s = some .waitCycle) :
    localOK s = true ∧ succeeds (requested s) ≠ true := by
  unfold diagnose at h
  unfold localOK
  repeat' first | split at h | solve | simp_all

/-- Even a complete and correct set of group traces may describe a cyclic
requested wait order. A successful retry can separately certify the drain. -/
theorem recovered {s : Recording} (h : diagnose s = some .waitCycle)
    (drain : succeeds (observed s) = true) :
    LocalSpec s ∧ ¬Feasible (requested s) ∧ Completion (observed s) := by
  have fact := cycle_facts h
  exact ⟨local_sound fact.1, fun f => fact.2 ((succeeds_iff _).mpr f),
    ((succeeds_iff _).mp drain).completion⟩

/-! ### Explain a stalled prefix -/

/-- A first unsatisfied wait before reaching a particular post. -/
def blocker (d : List Key) (k : Key) : List Atom → Option Key
  | [] => none
  | .post t :: p => if k == t then none else blocker d k p
  | .wait t :: p => if d.contains t then blocker d k p else some t

private theorem blocker_sound {d : List Key} {k q : Key} {p : List Atom}
    (h : blocker d k p = some q) :
    q ∉ d ∧ ∀ other, canPost other k p = true → q ∈ other := by
  induction p with
  | nil => contradiction
  | cons a p ih =>
    cases a with
    | post t =>
      rw [blocker] at h
      split at h
      · contradiction
      · next ne => simpa [canPost, ne] using ih h
    | wait t =>
      rw [blocker] at h
      split at h
      · exact ⟨(ih h).1, fun other ok =>
          (ih h).2 other (Bool.and_eq_true _ _ |>.mp ok).2⟩
      · next missing =>
        obtain rfl := Option.some.inj h
        exact ⟨by simpa using missing, fun _ ok =>
          List.contains_iff_mem.mp (Bool.and_eq_true _ _ |>.mp ok).1⟩

/-- Each triple gives the stalled call, a member rank, and an earlier wait at
that rank. Include all such ranks for each call. -/
abbrev Edge := Key × Nat × Key

def blockedBy (m : Machine) (d : List Key) : List Edge :=
  (m.calls.filter (!d.contains ·)).flatMap fun k =>
    (m.members k).filterMap fun r =>
      (m.code[r]?.bind (blocker d k)).map fun q => (k, r, q)

/-- The reported dependency holds in *every* completion order. -/
theorem blockedBy_sound {m : Machine} {d : List Key} {k q : Key} {r : Nat}
    (h : (k, r, q) ∈ blockedBy m d) :
    k ∈ m.calls ∧ k ∉ d ∧ r ∈ m.members k ∧ q ∉ d ∧
      ∀ other, Enabled m other k → q ∈ other := by
  obtain ⟨call, hc, hm⟩ := List.mem_flatMap.mp h
  obtain ⟨rank, hr, elem⟩ := List.mem_filterMap.mp hm
  simp only [Option.map_eq_some_iff, Option.bind_eq_some_iff, Prod.mk.injEq] at elem
  obtain ⟨b, ⟨p, hp, hb⟩, rfl, rfl, rfl⟩ := elem
  obtain ⟨hc', hd⟩ := List.mem_filter.mp hc
  obtain ⟨missing, required⟩ := blocker_sound hb
  refine ⟨hc', by simpa using hd, hr, missing, ?_⟩
  intro other ok
  obtain ⟨p', hp', reach⟩ := ok.2.2 rank hr
  obtain rfl := Option.some.inj (hp.symm.trans hp')
  exact required other ((canPost_iff _ _ _).mpr reach)

/-- Local coverage supplies a concrete post for every declared member. -/
theorem LocalSpec.posted {s : Recording} (h : LocalSpec s) (strict : Bool)
    {k : Key} {r : Nat} (hk : k ∈ s.calls) (hr : r ∈ s.members k) :
    ∃ p, (system s strict).code[r]? = some p ∧ Atom.post k ∈ p := by
  obtain ⟨g, i⟩ := k
  obtain ⟨t, ht, hi⟩ := mem_calls.mp hk
  have member : r ∈ t.group := by simpa [Recording.members, ht] using hr
  have pos := h.present t (List.mem_of_getElem? ht) r member
  have issuedHere : i ∈ issued s.streams[r] g := by
    rw [h.fifo r _ (List.getElem?_eq_getElem pos) g t ht]
    simpa [required, member] using hi
  obtain ⟨⟨op, j, n⟩, hs, ok⟩ := List.mem_filterMap.mp issuedHere
  refine ⟨s.streams[r].flatMap (expand strict), by simp [system, pos],
    List.mem_flatMap.mpr ⟨(op, j, n), hs, ?_⟩⟩
  simp only at ok
  split at ok
  · next eq =>
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at eq
    obtain ⟨rfl, hs | hs⟩ := eq <;> obtain rfl := Option.some.inj ok <;> simp [expand, hs]
  · contradiction

private theorem blocker_exists {k : Key} {p : List Atom} {d : List Key}
    (post : Atom.post k ∈ p) (stop : canPost d k p ≠ true) :
    ∃ q, blocker d k p = some q ∧ Atom.wait q ∈ p := by
  induction p with
  | nil => contradiction
  | cons a p ih =>
    cases a with
    | post t =>
      have ne : k ≠ t := fun eq => stop (by simp [canPost, eq])
      obtain ⟨q, hq, mem⟩ := ih (by simpa [ne] using post) (by simpa [canPost, ne] using stop)
      exact ⟨q, by simp [blocker, ne, hq], List.mem_cons_of_mem _ mem⟩
    | wait t =>
      by_cases seen : t ∈ d
      · obtain ⟨q, hq, mem⟩ := ih (by simpa using post) (by simpa [canPost, seen] using stop)
        exact ⟨q, by simp [blocker, seen, hq], List.mem_cons_of_mem _ mem⟩
      · exact ⟨t, by simp [blocker, seen], by simp⟩

private theorem valid_wait {s : Recording} {strict : Bool} {p : List Atom} {r : Nat} {q : Key}
    (h : LocalSpec s) (hp : (system s strict).code[r]? = some p) (mem : Atom.wait q ∈ p) :
    q ∈ s.calls := by
  simp only [system, List.getElem?_map, Option.map_eq_some_iff] at hp
  obtain ⟨stream, hs, rfl⟩ := hp
  obtain ⟨⟨op, k⟩, hk, wait⟩ := List.mem_flatMap.mp mem
  have eq : k = q := by
    cases op <;> cases strict <;> simp [expand] at wait <;> exact wait.symm
  exact eq ▸ (h.members _ _ hs _ hk).1

def Depends (m : Machine) (k q : Key) : Prop :=
  ∃ r, (k, r, q) ∈ blockedBy m (schedule m)

/-- Every unreachable call has a reported dependency on another unreachable
call, provided the rank streams cover the groups. -/
theorem blockedBy_complete {s : Recording} (h : LocalSpec s) (strict : Bool)
    {k : Key} (hk : k ∈ s.calls) (miss : k ∉ schedule (system s strict)) :
    ∃ q, q ∈ s.calls ∧ q ∉ schedule (system s strict) ∧ Depends (system s strict) k q := by
  let m := system s strict
  have blockedMember : ¬∀ r ∈ m.members k, ∃ p,
      m.code[r]? = some p ∧ Reaches (schedule m) k p :=
    fun ready => terminal m ⟨k, hk, miss, ready⟩
  obtain ⟨r, bad⟩ := Classical.not_forall.mp blockedMember
  obtain ⟨hr, bad⟩ := Classical.not_imp.mp bad
  obtain ⟨p, hp, post⟩ := h.posted strict hk hr
  obtain ⟨q, hq, mem⟩ := blocker_exists post
    (fun ok => bad ⟨p, hp, (canPost_iff _ _ _).mp ok⟩)
  refine ⟨q, valid_wait h hp mem, (blocker_sound hq).1, r, ?_⟩
  exact List.mem_flatMap.mpr ⟨k, List.mem_filter.mpr ⟨hk, by simpa using miss⟩,
    List.mem_filterMap.mpr ⟨r, hr, by rw [hp]; simpa using hq⟩⟩

/-- Follow dependencies until the path revisits a key. -/
private theorem finite_cycle {xs : List Key} {R : Key → Key → Prop}
    (step : ∀ k ∈ xs, ∃ q ∈ xs, R k q) (n : Nat) (seen : List Key) (k : Key)
    (hk : k ∈ xs) (sub : seen ⊆ xs) (unique : seen.Nodup)
    (path : ∀ v ∈ seen, Relation.TransGen R v k) (fuel : xs.length < seen.length + n) :
    ∃ a, Relation.TransGen R a a := by
  induction n generalizing seen k with
  | zero =>
    have bound := unique.length_le_of_subset sub
    omega
  | succ n ih =>
    by_cases found : k ∈ seen
    · exact ⟨k, path k found⟩
    obtain ⟨q, hq, edge⟩ := step k hk
    refine ih (k :: seen) q hq (List.cons_subset.mpr ⟨hk, sub⟩)
      (List.nodup_cons.mpr ⟨found, unique⟩) ?_ (by rw [List.length_cons]; omega)
    intro v hv
    rcases List.mem_cons.mp hv with rfl | visited
    · exact .single edge
    · exact (path _ visited).tail edge

def WaitCycle (m : Machine) : Prop :=
  ∃ k, Relation.TransGen (Depends m) k k

/-- The wait-cycle diagnostic always includes a nonempty directed cycle. -/
theorem wait_cycle {s : Recording} (h : diagnose s = some .waitCycle) :
    WaitCycle (requested s) := by
  obtain ⟨ok, fail⟩ := cycle_facts h
  let m := requested s
  let xs := pending m (schedule m)
  have step : ∀ k ∈ xs, ∃ q ∈ xs, Depends m k q := by
    intro k hk
    obtain ⟨call, miss⟩ := List.mem_filter.mp hk
    obtain ⟨q, hq, stuck, edge⟩ :=
      blockedBy_complete (local_sound ok) true call (by simpa [m, requested] using miss)
    exact ⟨q, List.mem_filter.mpr ⟨hq, by simpa [m, requested] using stuck⟩, edge⟩
  obtain ⟨k, hk⟩ : ∃ k, k ∈ xs := by
    simp only [succeeds, ne_eq, List.all_eq_true] at fail
    obtain ⟨k, bad⟩ := Classical.not_forall.mp fail
    obtain ⟨hk, miss⟩ := Classical.not_imp.mp bad
    exact ⟨k, List.mem_filter.mpr ⟨hk, by simpa [m] using miss⟩⟩
  exact finite_cycle step (xs.length + 1) [] k hk (by simp) (by simp) (by simp) (by simp)

/-- Rank, group and call counts followed by syncs, asynchronous submissions,
wait attempts (including timeouts and retries), timeouts and retries. -/
def statistics (s : Recording) : List Nat :=
  let ops := s.streams.flatten.map Prod.fst
  let syncs := ops.count .sync
  let posts := ops.count .submit
  let timeouts := (ops.filter fun | .timeout _ => true | _ => false).length
  let retries := ops.count .retry
  [s.streams.length, s.groups.length, s.calls.length, syncs, posts,
    ops.count .wait + timeouts + retries, timeouts, retries]

end Collectives.Overlap
