import Rule30.BobbinRelayRailTwentyThreeStrikeDialFind

/-! One moving control site announces the exact end at the first 46-tick mismatch. At the following tick the target itself reports the three-bit gate result. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Strike
open RingScan Carry Shadow.Control Counter Fifteen Fifteen.Branch.Pick
open Fifteen.Branch.Pick.Short.Growth Fifteen.Branch.Pick.Short
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

namespace Dial

def failed (x : Row) (t : Nat) :=
  46≤t ∧ Rule30.run x t (↑t-5) ≠ Rule30.run x (t-46) (↑(t-46:Nat)-5)

def result (x : Row) (j : Nat) := Rule30.run x (92*j+1) (92*↑j-6)

variable {n t j : Nat}

theorem raw (x : Row) (t : Nat) :
    Rule30.run x t (↑t-5) = atPin x t := by
  unfold atPin sample frame
  apply congrArg (Rule30.run x t)
  unfold pin
  omega

theorem actual (x : Row) (j : Nat) :
    result x j = target x (width j+1) := by
  unfold result target sample frame width
  apply congrArg (Rule30.run x (92*j+1))
  unfold pin
  omega

theorem first (p : 0<n) (s a b : Bool) (l : t≤92*n) :
    failed (seed n s a b) t ↔ t=92*n := by
  have h := ready n p
  unfold failed seed install
  rw [raw,raw]
  constructor
  · rintro ⟨u,e⟩
    apply Classical.byContradiction
    intro u₁
    have w : t<92*n := by omega
    apply e
    have z := h.again s (a ^^ dataSign n (timer n)) (b ^^ targetSign n (timer n))
      (t-46) (by unfold width; omega)
    rw [Nat.sub_add_cancel u] at z
    exact z
  · intro eq
    subst t
    refine ⟨by omega,?_⟩
    change atPin _ (width n)≠_
    rw [h.hit]
    have z (i : Nat) (r : 46*i<width n) (a b : Bool) :
        atPin (row n (timer n) s a b) (46*i)=s := by
      induction i with
      | zero => exact (initial _ _ _ _ _).1
      | succ i ih =>
        rw [Nat.mul_succ,h.again _ _ _ _ (by omega),ih (by omega)]
    rw [show 92*n-46=46*(2*n-1) by omega,z _ (by unfold width; omega)]
    cases s <;> decide

theorem ignored (p : 0<n) (a a' b : Bool) (l : j<n) :
    result (seed n true a b) j=result (seed n true a' b) j := by
  rw [actual,actual]
  exact quiet (ready n p) a a' b l

theorem toffoli (p : 0<n) (s a b : Bool) :
    result (seed n s a b) n = (b ^^ (s && a)) := by
  rw [actual]
  exact controlled (ready n p) s a b

end Dial

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Strike
