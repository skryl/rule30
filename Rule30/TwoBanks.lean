import Rule30.CheckedStrip
import Rule30.Writeback

/-!
The freshly written X bit is itself an address. It selects which cell
of a second two-cell bank Y gets written. One more register R reads that
second write. These stages operate concurrently on one Rule 30 orbit.
-/
namespace Rule30.TwoBanks
open CheckedStrip Pulse Plan.Packed Writeback

abbrev Bank := Bool × Bool

def get (p : Bank) (j : Bool) : Bool := if j then p.2 else p.1

def toggle (p : Bank) (j : Bool) : Bank := (p.1 ^^ !j,p.2 ^^ j)

theorem toggled (p : Bank) (j k : Bool) :
    get (toggle p j) k = (get p k ^^ decide (j=k)) := by
  cases j <;> cases k <;> rfl

/-- Both variants have the same memory operations. The compact one
uses a 32-bit program. The direct version uses a 44-bit program and
needs no polarity correction on its output. -/
def lag (direct : Bool) := if direct then 3404 else 2760

structure State where
  direct : Bool
  clock : Bool
  X : Bank
  Y : Bank
  R : Bool
  deriving DecidableEq, Repr

def State.key (s : State) := s.clock.toNat + 2*s.X.2.toNat + 4*s.X.1.toNat
def State.index (s : State) := s.key + 8*s.Y.2.toNat + 16*s.Y.1.toNat
def State.lane (s : State) := s.index + 32*s.R.toNat
def State.addr (s : State) := get s.X (!s.clock)
def State.prev (s : State) := get s.X s.clock

def parse (q : Bool) (i : Nat) : State :=
  ⟨q,i.testBit 0,(i.testBit 2,i.testBit 1),(i.testBit 4,i.testBit 3),i.testBit 5⟩

def cycle (s : State) : State :=
  ⟨s.direct,!s.clock,toggle s.X s.clock,toggle s.Y s.addr,s.R ^^ Nat.testBit (if s.direct then 0x87dbc995 else 0x057f364c) s.index⟩

def execute (s : State) : Nat → State
  | 0 => s
  | n+1 => cycle (execute s n)

def polarity (s : State) := if s.direct then s.R else s.R ^^ Nat.testBit 0xa3 s.key

def probe (s : State) := polarity s ^^ get s.Y s.prev

def layout (s : State) : Nat → Bool
  | 0 => s.R
  | 1 => s.Y.1
  | 2 => s.Y.2
  | 3 => s.X.1
  | 4 => s.X.2
  | 5 => s.clock
  | i+6 => Nat.testBit (if s.direct then 0xe3e2d4aba52 else 0x936e0981) i

def Loaded (x : Row) (s : State) := Ready x 50 (layout s)
def seed (s : State) : Row := fun j =>
  decide (0 ≤ j ∧ j < 50) && layout s j.toNat

theorem finite (s : State) (j : Int) (h : j < 0 ∨ (if s.direct then 50 else 38) ≤ j) :
    seed s j = false := by
  by_cases e : 0 ≤ j ∧ j < 50
  · rw [seed,decide_eq_true e,Bool.true_and]
    have sm : s.direct = false := by
      cases b : s.direct
      · rfl
      · simp [b] at h; omega
    rw [if_neg (by simp [sm])] at h
    have k : 32 ≤ j.toNat - 6 := by omega
    rw [show j.toNat = j.toNat-6+6 by omega,layout,sm]
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show 0x936e0981 < 2^32 by decide)
      (Nat.pow_le_pow_right (by decide) k))
  simp [seed,e]

theorem initial (s : State) : Loaded (seed s) s := by
  intro i
  simp [seed,show (↑i:Int) < 50 ↔ i < 50 by omega]

def beginRow (q : Bool) := snapshot 64 (fun i => layout (parse q i)) 50
def endRow (q : Bool) := snapshot 64 (fun i => layout (cycle (parse q i))) 50

set_option maxRecDepth 16000 in
set_option maxHeartbeats 7000000 in
theorem verified : ∀ q : Bool, evolve 64 (beginRow q) 4096 = endRow q ∧
    (evolve 64 (beginRow q) (lag q) &&& ones 64) = pack (fun i => probe (parse q i)) 64 := by
  decide +kernel

variable {s : State} {x : Row}

theorem repr (s : State) : s.lane < 64 ∧ parse s.direct s.lane = s := by
  rcases s with ⟨q,a,⟨b,c⟩,⟨d,e⟩,f⟩
  decide +revert +kernel

theorem Loaded.step (h : Loaded x s) :
    Loaded (cell x 4096) (cycle s) ∧ cell x (lag s.direct) 0 = probe s := by
  have ok := verified s.direct
  obtain ⟨fit,xs⟩ := repr s
  have hi : Ready x 50 (layout (parse s.direct s.lane)) := by rw [xs];exact h
  have own (i : Nat) : bit 64 (beginRow s.direct) i s.lane = x i :=
    (CheckedStrip.get (f:=fun j => layout (parse s.direct j)) (w:=50) fit i).trans (hi i).symm
  have same := advance fit ok.1 hi
  rw [xs] at same
  refine ⟨same,?_⟩
  have y := congrArg (fun r : Nat => r.testBit s.lane) ok.2
  simp only [Nat.testBit_and,ones_bit,pack_bit,fit,decide_true,Bool.and_true,Bool.true_and,xs] at y
  have a := trace own (lag s.direct) 0
  simpa [bit,y] using a.symm

theorem Loaded.forever (h : Loaded x s) (n : Nat) :
    Loaded (cell x (4096*n)) (execute s n) := by
  induction n with
  | zero =>
    have z : cell x 0 = x := funext (fun j => start x j)
    rwa [Nat.mul_zero,z,execute]
  | succ n ih =>
    rw [Nat.mul_succ,step_rows,execute]
    exact ih.step.1

end Rule30.TwoBanks
