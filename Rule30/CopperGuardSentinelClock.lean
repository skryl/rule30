import Rule30.CopperGuardSentinel

/-!
A two-observation emptiness test. The first strobe depends on
the command number and the initial age alone. At any genuine
guarded launch the same ray has changed exactly on nonempty.
Two possible sampling times in the current zero-pop interval
can also orient the result as one raw bit.
-/
namespace Rule30.Copper.GuardSentinel
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock)
open Queue.Binary (age body)
open Pulse (Word)

def packed (w : Word) := GuardFork.encode (guard w)
def valid (w : Word) := decide (w≠[])

theorem present (w : Word) : decide (body (packed w)%2=1)=valid w := by
  cases w with
  | nil => rfl
  | cons b w =>
    change decide ((1+false.toNat+2*body _)%2=1)=_
    simp [valid]

theorem anchorGap (j : Nat) (w : Word) :
    age j w=2^j+2^(j+1)*(body w+2) := by
  rw [age,Nat.pow_succ,Nat.mul_assoc]
  calc
    _ = 2^j*(1+2*(body w+2)) := by congr 1;omega
    _ = _ := by rw [Nat.mul_add _ 1,Nat.mul_one]

theorem entryBound (p : CTS.Program) (w : Word) (i : Nat) :
    age 0 (GuardFork.input p w true)≤2^GuardFork.inner p w i := by
  have a := (Queue.Binary.bounds (GuardFork.input p w true)).2
  rw [(GuardFork.length p w).2,Nat.pow_succ] at a
  have h := Nat.pow_le_pow_right (show 0<(2:Nat) by decide)
    (show GuardFork.index p w+3≤GuardFork.inner p w i by
      unfold GuardFork.inner GuardFork.enter GuardFork.send GuardFork.cycle;omega)
  rw [Nat.pow_add] at h
  have := Nat.two_pow_pos (GuardFork.index p w)
  rw [age,Nat.pow_zero,Nat.one_mul]
  omega

def prior (c : Clock) (j : Nat) := 2^j-c.E
def sample (c : Clock) (j u : Nat) := c.row u (c.tap (j+1))
def adjustment (c : Clock) (j : Nat) :=
  if sample c j (prior c j) then 2^(j+1) else 0

variable {c : Clock} {j n : Nat} {w : Word}

theorem before (a : c.E≤2^j) (e : c.E+n=age j (packed w)) : prior c j<n := by
  rw [anchorGap] at e
  have g := Nat.mul_pos (Nat.two_pow_pos (j+1)) (show 0<body (packed w)+2 by omega)
  unfold prior
  omega

theorem pulse (a : c.E≤2^j) (e : c.E+n=age j (packed w)) :
    sample c j n=(sample c j (prior c j) ^^ valid w) := by
  rw [anchorGap] at e
  rw [show n=prior c j+2^(j+1)*(body (packed w)+2) by unfold prior;omega,
    sample,c.stride]
  rw [show (body (packed w)+2)%2=body (packed w)%2 by omega,present]
  rfl

theorem pair (a : c.E≤2^j) (e : c.E+n=age j (packed w)) :
    (sample c j n=sample c j (prior c j) ↔ w=[]) ∧
      sample c j (n+2^(j+1))=(!sample c j n) := by
  refine ⟨?_,Bool.eq_not_of_ne (c.front _ _).1⟩
  rw [pulse a e,valid]
  cases sample c j (prior c j) <;> simp

theorem raw (a : c.E≤2^j) (e : c.E+n=age j (packed w)) :
    sample c j (n+adjustment c j)=valid w := by
  rw [adjustment]
  split
  · rename_i h
    rw [(pair a e).2,pulse a e,h]
    cases valid w <;> decide
  rename_i h
  rw [Nat.add_zero,pulse a e,Bool.eq_false_iff.mpr h,Bool.false_xor]

theorem short (c : Clock) (j : Nat) : adjustment c j<3*2^j := by
  unfold adjustment
  have := Nat.two_pow_pos j
  rw [Nat.pow_succ]
  split <;> omega

end Rule30.Copper.GuardSentinel
