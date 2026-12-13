import Rule30.Simulation

/-!
A checked specification for the proposed reduction. Reading a one at a
designated instruction is the event of interest. The empty tape is silent.
A pass reads exactly the original tape, including any gaps in its encoding.

The final theorem is conditional. This file constructs no universal Rule 30
encoder, and assumes no theorem about Turing machines.
-/
namespace Rule30.Plan

open CTS

abbrev Slot := Option Bool

def erase (u : List Slot) := u.filterMap id

def pack (d : Nat) (w : List Bool) : List Slot :=
  w.map some ++ List.replicate (d - w.length) none

@[simp] theorem erase_pack (d : Nat) (w : List Bool) : erase (pack d w) = w := by
  simp [pack, erase, List.filterMap_replicate]
  exact List.filterMap_some

theorem pack_length {d : Nat} {w : List Bool} (fits : w.length ≤ d) :
    (pack d w).length = d := by
  simp [pack]
  omega

structure Target where
  prog : Program
  mark : Fin prog.size
  width : Nat
  expands : 2 ≤ width
  fits : ∀ i, (prog.rules i).length ≤ width

namespace Target

variable (p : Target)

abbrev Phase := Fin p.prog.size

def inc (q : p.Phase) : p.Phase :=
  ⟨(q.val + 1) % p.prog.size, Nat.mod_lt _ p.prog.positive⟩

/-- One storage slot is a bit or a gap. Only bits advance the phase. -/
structure Frame (p : Target) where
  q : p.Phase
  cells : List Slot

def start (w : List Bool) : Frame p :=
  ⟨⟨0, p.prog.positive⟩, pack (max 1 w.length) w⟩

def source (s : Frame p) : Config p.prog := ⟨s.q, erase s.cells⟩

theorem source_start (w : List Bool) : p.source (p.start w) = initial p.prog w := by
  simp [source, start, initial]

def marked (c : Config p.prog) : Prop :=
  c.phase = p.mark ∧ c.tape.head? = some true

def emit (q : p.Phase) (b : Bool) := if b then p.prog.rules q else []

def scan (q : p.Phase) : List Slot → Frame p
  | [] => ⟨q, []⟩
  | none :: us =>
    let r := scan q us
    ⟨r.q, pack p.width [] ++ r.cells⟩
  | some b :: us =>
    let r := scan (p.inc q) us
    ⟨r.q, pack p.width (p.emit q b) ++ r.cells⟩

def sees (q : p.Phase) : List Slot → Bool
  | [] => false
  | none :: us => sees q us
  | some b :: us => (q == p.mark && b) || sees (p.inc q) us

def advance (s : Frame p) := p.scan s.q s.cells

def reports (s : Frame p) := p.sees s.q s.cells = true

theorem size (q : p.Phase) (u : List Slot) :
    (p.scan q u).cells.length = p.width * u.length := by
  induction u generalizing q with
  | nil => simp [scan]
  | cons b us ih =>
    cases b with
    | none =>
      simp only [scan, List.length_append, pack_length (w := []) (Nat.zero_le p.width),
        ih, List.length_cons, Nat.mul_succ]
      exact Nat.add_comm _ _
    | some b =>
      have h : (p.emit q b).length ≤ p.width := by
        cases b
        · exact Nat.zero_le _
        · exact p.fits q
      simp only [scan, List.length_append, pack_length h, ih, List.length_cons, Nat.mul_succ]
      exact Nat.add_comm _ _

def during (c : Config p.prog) (n : Nat) : Prop :=
  ∃ i < n, p.marked (iterateSource next c i)

private theorem split_first (c : Config p.prog) (n : Nat) :
    p.during c (n+1) ↔ p.marked c ∨ p.during (next c) n := by
  constructor
  · rintro ⟨i, hi, h⟩
    cases i with
    | zero => exact Or.inl h
    | succ i => exact Or.inr ⟨i, by omega, h⟩
  · rintro (h | ⟨i, hi, h⟩)
    · exact ⟨0, by omega, h⟩
    · exact ⟨i+1, by omega, h⟩

private theorem pop (q : p.Phase) (b : Bool) (v : List Bool) :
    next (p := p.prog) ⟨q, b :: v⟩ = ⟨p.inc q, v ++ p.emit q b⟩ := by
  cases b <;> simp [next, emit, inc]

/-- Generalize to an arbitrary already-written suffix. It remains ahead of
the new output and cannot be read before the end of this pass. -/
theorem pass (q : p.Phase) (u : List Slot) (suffix : List Bool) :
    let c : Config p.prog := ⟨q, erase u ++ suffix⟩
    let r := p.source (p.scan q u)
    iterateSource next c (erase u).length = ⟨r.phase, suffix ++ r.tape⟩ ∧
    (p.sees q u = true ↔ p.during c (erase u).length) := by
  induction u generalizing q suffix with
  | nil => simp [erase, scan, sees, source, iterateSource, during]
  | cons a us ih =>
    cases a with
    | none =>
      have e : erase (none :: us) = erase us := rfl
      have ep (xs : List Slot) : erase (pack p.width [] ++ xs) = erase xs := by
        simp [erase, pack, List.filterMap_replicate]
      simp only [scan, sees, source, e, ep]
      exact ih q suffix
    | some b =>
      have e : erase (some b :: us) = b :: erase us := rfl
      have ep (xs : List Slot) :
          erase (pack p.width (p.emit q b) ++ xs) = p.emit q b ++ erase xs :=
        (List.filterMap_append).trans (by rw [show List.filterMap id (pack p.width (p.emit q b)) =
          p.emit q b from erase_pack _ _]; rfl)
      simp only [scan, sees, source, e, ep, List.cons_append, List.length_cons,
        iterateSource, split_first, pop, List.append_assoc, Bool.or_eq_true,
        Bool.and_eq_true, beq_iff_eq]
      obtain ⟨tape, hit⟩ := ih (p.inc q) (suffix ++ p.emit q b)
      simp only [source, List.append_assoc] at tape hit
      exact ⟨tape, or_congr (by simp [marked]) hit⟩

theorem pass_spec (s : Frame p) :
    iterateSource next (p.source s) (p.source s).tape.length = p.source (p.advance s) ∧
    (p.reports s ↔ p.during (p.source s) (p.source s).tape.length) := by
  simpa [source, advance, reports] using p.pass s.q s.cells []

private theorem steps_add (c : Config p.prog) (n m : Nat) :
    iterateSource next c (n+m) = iterateSource next (iterateSource next c n) m := by
  induction n generalizing c with
  | zero => simp [iterateSource]
  | succ n ih => rw [Nat.succ_add, iterateSource]; exact ih _

private theorem need_bit (c : Config p.prog) (t : Nat)
    (fires : p.marked (iterateSource next c t)) : 0 < c.tape.length := by
  apply Nat.pos_of_ne_zero
  intro h
  obtain ⟨q, w⟩ := c
  have hw : w = [] := List.length_eq_zero_iff.mp h
  subst w
  have eq : iterateSource next (Config.mk (p := p.prog) q []) t = ⟨q, []⟩ := by
    clear fires
    induction t with
    | zero => rfl
    | succ t ih => exact ih
  simp [eq, marked] at fires

/-- All finite source times are covered up to a silent empty tape. -/
theorem reach_iff (s : Frame p) :
    Halts next p.marked (p.source s) ↔ Halts p.advance p.reports s := by
  constructor
  · rintro ⟨t, hit⟩
    induction t using Nat.strongRecOn generalizing s with
    | ind t ih =>
      obtain ⟨eq, fires⟩ := p.pass_spec s
      by_cases early : t < (p.source s).tape.length
      · exact ⟨0, fires.mpr ⟨t, early, hit⟩⟩
      · have pos := p.need_bit _ t hit
        have later : p.marked (iterateSource next (p.source (p.advance s))
            (t - (p.source s).tape.length)) := by
          rw [← eq, ← p.steps_add, Nat.add_sub_of_le (by omega)]
          exact hit
        obtain ⟨n, hn⟩ := ih _ (by omega) _ later
        exact ⟨n+1, hn⟩
  · rintro ⟨n, hn⟩
    induction n generalizing s with
    | zero =>
      obtain ⟨i, _, hi⟩ := (p.pass_spec s).2.mp hn
      exact ⟨i, hi⟩
    | succ n ih =>
      obtain ⟨i, hi⟩ := ih (p.advance s) hn
      exact ⟨(p.source s).tape.length + i, by rw [p.steps_add, (p.pass_spec s).1]; exact hi⟩

/-- A decoder can ask for successively larger finite windows. -/
def window (x : Row) (r : Nat) :=
  List.ofFn fun i : Fin (2*r + 1) => x ((i.val : Int) - r)

/-- The missing construction, parameterized by the source compiler's
input map. Use the identity for a simulator handling every initial tape.
Effectivity of the external seed and of the concrete encoding, readout
and clock must be justified separately. -/
structure Construction (p : Target) {Y : Type} (seed : Y → List Bool) where
  enc : Encoding
  det : Detector
  Rel : Frame p → Row → Prop
  init : ∀ y, Rel (p.start (seed y)) (enc.row (seed y))
  read : List Bool → Option (Frame p)
  complete : ∀ s x, Rel s x → ∃ r, read (window x r) = some s
  sound : ∀ s x, Rel s x → ∀ r v, read (window x r) = some v → v = s
  ticks : Frame p → Nat
  positive : ∀ s, 0 < ticks s
  hit : ∀ s x, Rel s x → p.reports s → ∃ j ≤ ticks s, det.fires (run x j)
  advance : ∀ s x, Rel s x → ¬ p.reports s →
    Rel (p.advance s) (run x (ticks s)) ∧ ∀ j < ticks s, ¬ det.fires (run x j)

namespace Construction

variable {p : Target} {Y : Type} {seed : Y → List Bool} (c : p.Construction seed)

theorem unique {x : Row} {u v : Frame p}
    (hu : c.Rel u x) (hv : c.Rel v x) : u = v := by
  obtain ⟨r, hr⟩ := c.complete u x hu
  exact c.sound v x hv r u hr

def simulation : Simulation p.advance p.reports c.det where
  Rel := c.Rel
  finish := by
    intro s x h m
    obtain ⟨j, _, hj⟩ := c.hit s x h m
    exact ⟨j, hj⟩
  advance := fun {s x} h m => ⟨c.ticks s, c.positive s, c.advance s x h m⟩

/-- Time of the nth checkpoint when the first n passes are silent. -/
def elapsed (s : Frame p) : Nat → Nat
  | 0 => 0
  | n+1 => c.ticks s + elapsed (p.advance s) n

/-- A single uninterrupted orbit contains the full decoded sequence up to
the first marked pass. There is no re-encoding at pass boundaries. -/
theorem checkpoints {s : Frame p} {x : Row} (rel : c.Rel s x) (n : Nat)
    (silent : ∀ i < n, ¬ p.reports (iterateSource p.advance s i)) :
    let state := iterateSource p.advance s n
    let t := c.elapsed s n
    n ≤ t ∧ c.Rel state (run x t) ∧
    (∃ r, c.read (window (run x t) r) = some state) ∧
    ∀ j < t, ¬ c.det.fires (run x j) := by
  induction n generalizing s x with
  | zero =>
    exact ⟨Nat.le_refl _, rel, c.complete _ _ rel, fun j hj => (Nat.not_lt_zero j hj).elim⟩
  | succ n ih =>
    obtain ⟨next, quiet⟩ := c.advance s x rel (silent 0 (by omega))
    obtain ⟨ge, hs, read, aux⟩ := ih next (fun i hi => silent (i+1) (by omega))
    have := c.positive s
    simp only [iterateSource, elapsed, run_add]
    refine ⟨by omega, hs, read, ?_⟩
    intro j hj
    by_cases h : j < c.ticks s
    · exact quiet j h
    · have ht := aux (j-c.ticks s) (by omega)
      rwa [← run_add, Nat.add_sub_of_le (by omega)] at ht

/-- This implication includes no universal-machine assumption. -/
theorem correct (y : Y) :
    Halts next p.marked (initial p.prog (seed y)) ↔
    c.det.eventually (c.enc.row (seed y)) := by
  rw [← p.source_start, p.reach_iff]
  exact c.simulation.correct (c.init y)

end Construction

end Target

/-- A test case only. The third instruction signals on 1, even though its
appendant is empty. -/
def pilot : Target where
  prog := ⟨3, by decide, fun i =>
    if i.val = 0 then [true, false] else if i.val = 1 then [false, true] else []⟩
  mark := ⟨2, by decide⟩
  width := 2
  expands := by decide
  fits := by
    intro i
    dsimp
    split
    · decide
    · split <;> decide

example : (pilot.advance (pilot.start [true,true,false])).cells =
    [some true,some false,some false,some true,none,none] := by decide
example : pilot.sees ⟨0, by decide⟩ [some false, none, some false, some true] = true := by decide
example : pilot.sees ⟨0, by decide⟩ [none, some false, some true] = false := by decide
example : pilot.sees ⟨0, by decide⟩ [some false, some false, some false] = false := by decide
example : (pilot.advance (pilot.start [true,true])).q = pilot.mark := by decide

end Rule30.Plan
