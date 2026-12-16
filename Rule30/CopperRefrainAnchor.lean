import Rule30.CopperBellowsResult

/-! Read the reference polarity independently at each physical rank. All initially aligned ranks retain their exact old times. Once a correction is needed, two or four dyadic units suffice, with a nondecreasing total delay. -/
namespace Rule30.Copper.Refrain
open DoubleRelay.Bobbin
open Rotor.Front.Pair.Compass
open Queue.Binary (age body parse elapsed Move)
open Queue.Fast (Clock shape)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Tower.Sentry.Canal hiding extra
open Pulse (Word)
open Ruler (frame)
open Track.Latch.Pair (payload)
open GuardFork (Socket)
open Chant (program)
open Track (Lane Sym)
open Track.Mirror (X Y Letter extra)
open Track.Latch.Script (alphabet controller)
open Track.Latch.Silence (front_pick selected_at)
open Track (Triple High)

set_option Elab.async false
set_option maxRecDepth 6200

variable (c : Clock)

/-- Reference at absolute age 2^j modulo the tap period. -/
def pin (j : Nat) := c.row (c.offset (2^j) (j+2)) (c.tap (j+1))
def straight (j : Nat) := (List.range (j+1)).all (pin c)
def units (j : Nat) := if pin c j then (if straight c j then 0 else 2) else 1
def slack (j : Nat) := 2^(j+1)*units c j

theorem consecutive (j : Nat) : straight c j=true ↔ ∀i,i≤j → pin c i=true := by
  simp [straight,List.all_eq_true,Nat.lt_succ_iff]

theorem zero (j : Nat) (h : ∀i,i≤j → pin c i=true) : slack c j=0 := by
  rw [slack,units,h _ (Nat.le_refl _),(consecutive c j).mpr h]
  simp

theorem bound (j : Nat) : slack c j≤4*2^j := by
  rw [slack,Nat.pow_succ,units]
  split
  · split <;> omega
  omega

theorem monotone (j : Nat) : slack c j≤slack c (j+1) := by
  by_cases h : straight c (j+1)=true
  · rw [zero c j (fun i a => (consecutive c _).mp h _ (by omega))]
    exact Nat.zero_le _
  have r := bound c j
  conv => rhs; rw [slack,units,if_neg h,Nat.pow_succ _ (j+1),Nat.pow_succ _ j]
  split <;> omega

private theorem ageGap (j : Nat) (b : Bool) (w : Word) :
    age j (b::w)=2^j+2^(j+1)*(3+b.toNat+2*body w) := by
  rw [age,body,Nat.pow_succ,Nat.mul_assoc]
  rw [show 2*(1+b.toNat+2*body w)+5=1+2*(3+b.toNat+2*body w) by omega,
    Nat.mul_add,Nat.mul_one]

theorem origin {j n : Nat} {b : Bool} {w : Word}
    (e : c.E+n=age j (b::w)) :
    c.row n (c.tap (j+1))=if pin c j then b else !b := by
  have d := c.offset_age (2^j) (j+2)
  rw [Nat.pow_succ _ (j+1),Nat.mul_assoc] at d
  rw [ageGap] at e
  have a : n+2^(j+1)*(2*(c.E+1))=
      c.offset (2^j) (j+2)+2^(j+1)*(3+b.toNat+2*body w) := by omega
  have r := congrArg (fun t => c.row t (c.tap (j+1))) a
  dsimp only at r
  rw [c.stride,c.stride,decide_eq_false (by omega),Bool.xor_false] at r
  rw [r,pin]
  cases b <;> cases h : c.row (c.offset (2^j) (j+2)) (c.tap (j+1)) <;>
    simp [Bool.toNat] <;> omega

theorem raw {j n : Nat} {b : Bool} {w : Word}
    (e : c.E+n=age j (b::w)) :
    c.row (n+slack c j) (c.tap (j+1))=b := by
  rw [slack,c.stride,origin c e,units]
  cases pin c j <;> cases straight c j <;> cases b <;> decide

end Rule30.Copper.Refrain
