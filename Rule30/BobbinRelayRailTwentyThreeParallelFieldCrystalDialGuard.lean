import Rule30.BobbinRelayRailTwentyThreeParallelFieldCrystalDialThirdWind

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
The exact fastest path from one input. A downstream blocker matters
only while every earlier one has been clear. In that case it still has
its initial value. The other (even) cells on this path start low.
-/

namespace Field.Crystal.Dial
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x s : Tape} {n i k t r l m w j : Nat} {u v z a b : Trace}

namespace Path

variable {y : Tape}

def Quiet (x : Tape) (n t : Nat) :=
  ∀j, n<j → j≤n+2*t → x j=false

def Gate (x : Tape) (n t : Nat) := ∀j<t,x (n+2*j+1)=false
def Gaps (x : Tape) (n t : Nat) := ∀j<t,x (n+2*j+2)=false

theorem openLane (a : Gate x n t) (b : Gaps x n t) : Quiet x n t := by
  intro j l h
  by_cases e : (j-n)%2=0
  · rw [show j=n+2*((j-n)/2-1)+2 by omega,b _ (by omega)]
  rw [show j=n+2*((j-n)/2)+1 by omega,a _ (by omega)]

theorem clear (h : Quiet x n t) (d : k≤t) :
    ∀j,n+2*k<j → j≤n+2*t+1 → steps x k j=x j := by
  induction k with
  | zero => intro j a b;rfl
  | succ k ih =>
    intro j a b
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 2≤j)
    have g := ih (by omega)
    rw [Nat.add_comm 2 m,steps,push,g _ (by omega) (by omega),
      g _ (by omega) (by omega),g _ (by omega) (by omega),
      h m (by omega) (by omega),h (m+1) (by omega) (by omega)]
    simp

theorem outside (h : ∀j, n<j → x j=y j) (t : Nat) :
    ∀j,n+2*t<j → steps x t j=steps y t j := by
  induction t with
  | zero => exact h
  | succ t ih =>
    intro j a
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 2≤j)
    rw [Nat.add_comm 2 m,steps,steps,push,push,ih _ (by omega),ih _ (by omega),ih _ (by omega)]

theorem same (h : ∀j, n<j → x j=y j) (e : Gaps x n t) :
    steps x t (n+2*t)=steps y t (n+2*t) ↔ x n=y n ∨ ¬Gate x n t := by
  induction t with
  | zero => simp [Gate,steps]
  | succ t ih =>
    have d : Gaps x n t := fun _ l => e _ (by omega)
    have q := ih d
    have g := outside h t
    have b : Gate x n (t+1) ↔ Gate x n t ∧ x (n+2*t+1)=false := by
      refine ⟨fun f=>⟨fun _ l=>f _ (by omega),f _ (by omega)⟩,fun f j l=>?_⟩
      by_cases j' : j=t
      · rw [j'];exact f.2
      exact f.1 j (by omega)
    have r (a b c d : Bool) : (a ^^ (b || c))=(a ^^ (b || d)) ↔ b=true ∨ c=d := by decide +revert
    rw [Nat.mul_succ,←Nat.add_assoc,steps,steps,push,push,
      ←g (_+2) (by omega),←g (_+1) (by omega),r,q,b]
    by_cases l : Gate x n t
    · rw [clear (openLane l d) (Nat.le_refl _) _ (by omega) (by omega)]
      cases x (n+2*t+1) <;> simp [l]
    simp [l]

end Path

end Field.Crystal.Dial

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
