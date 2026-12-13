import Rule30.Basic

/-!
These theorems consume a simulation invariant. They do not assert that
one exists for a universal cyclic tag program.
-/

namespace Rule30

/-- A nonempty period, indexed outwards from the finite part of a row. -/
structure Period where
  bits : List Bool
  positive : 0 < bits.length

def Period.read (p : Period) (n : Nat) : Bool :=
  p.bits.get ⟨n % p.bits.length, Nat.mod_lt n p.positive⟩

/-- A finite input between fixed periodic tails. A computability reduction
also requires effective implementations of both `start` and `data`. This
structure alone does not impose computability on arbitrary Lean functions. -/
structure Encoding where
  left : Period
  right : Period
  start : List Bool → Int
  data : List Bool → List Bool

def Encoding.row (e : Encoding) (w : List Bool) : Row := fun i =>
  if i < e.start w then
    e.left.read (e.start w - i - 1).toNat
  else
    let j := (i - e.start w).toNat
    if h : j < (e.data w).length then (e.data w).get ⟨j, h⟩
    else e.right.read (j - (e.data w).length)

/-- A fixed finite pattern at a fixed location. -/
structure Detector where
  start : Int
  pattern : List Bool
  nonempty : pattern ≠ []

def Detector.fires (d : Detector) (x : Row) : Prop :=
  ∀ j : Fin d.pattern.length, x (d.start + j.val) = d.pattern.get j

def Detector.eventually (d : Detector) (x : Row) : Prop :=
  ∃ t, d.fires (run x t)

section

variable {C : Type}

/-- Run a source transition function for a given number of steps. -/
def iterateSource (next : C → C) (c : C) : Nat → C
  | 0 => c
  | n+1 => iterateSource next (next c) n

def Halts (next : C → C) (done : C → Prop) (c : C) : Prop :=
  ∃ n, done (iterateSource next c n)

/-- A relation can ignore discarded information. Each source step may take a
different positive duration. Its half-open time interval excludes false
alarms, including at its first tick. Halting may incur a reporting delay. -/
structure Simulation (next : C → C) (done : C → Prop) (det : Detector) where
  Rel : C → Row → Prop
  finish : ∀ {c x}, Rel c x → done c → det.eventually x
  advance : ∀ {c x}, Rel c x → ¬ done c →
    ∃ k : Nat, 0 < k ∧ Rel (next c) (run x k) ∧
      (∀ j, j < k → ¬ det.fires (run x j))

variable {next : C → C} {done : C → Prop} {det : Detector}

theorem Simulation.correct (s : Simulation next done det) {c : C} {x : Row}
    (hrel : s.Rel c x) : Halts next done c ↔ det.eventually x := by
  constructor
  · rintro ⟨n, hn⟩
    induction n generalizing c x with
    | zero => exact s.finish hrel hn
    | succ n ih =>
      by_cases hc : done c
      · exact s.finish hrel hc
      · obtain ⟨k, _, hnext, _⟩ := s.advance hrel hc
        obtain ⟨t, ht⟩ := ih hnext hn
        exact ⟨k + t, by rw [run_add]; exact ht⟩
  · rintro ⟨t, ht⟩
    induction t using Nat.strongRecOn generalizing c x with
    | ind t ih =>
      by_cases hc : done c
      · exact ⟨0, hc⟩
      · obtain ⟨k, hk, hnext, quiet⟩ := s.advance hrel hc
        have hle : k ≤ t := Nat.le_of_not_gt (fun hlt => quiet t hlt ht)
        have hfire : det.fires (run (run x k) (t - k)) := by
          rw [← run_add, Nat.add_sub_of_le hle]
          exact ht
        obtain ⟨n, hn⟩ := ih (t - k) (by omega) hnext hfire
        exact ⟨n + 1, hn⟩

end

namespace CTS

/-- A nonempty cyclic list of appendants. -/
structure Program where
  size : Nat
  positive : 0 < size
  rules : Fin size → List Bool

structure Config (p : Program) where
  phase : Fin p.size
  tape : List Bool

def initial (p : Program) (w : List Bool) : Config p :=
  ⟨⟨0, p.positive⟩, w⟩

def halted {p : Program} (c : Config p) : Prop := c.tape = []

/-- Pop a bit, append the current rule only for 1, then rotate.
The empty tape is an absorbing halted configuration. -/
def next {p : Program} (c : Config p) : Config p :=
  match c.tape with
  | [] => c
  | b :: rest =>
    ⟨⟨(c.phase.val + 1) % p.size, Nat.mod_lt _ p.positive⟩,
      if b then rest ++ p.rules c.phase else rest⟩

structure Certificate (p : Program) where
  encoding : Encoding
  detector : Detector
  sim : Simulation (@next p) (@halted p) detector
  init : ∀ w, sim.Rel (initial p w) (encoding.row w)

theorem Certificate.correct {p : Program} (cert : Certificate p) (w : List Bool) :
    Halts next halted (initial p w) ↔ cert.detector.eventually (cert.encoding.row w) :=
  cert.sim.correct (cert.init w)

end CTS
end Rule30
