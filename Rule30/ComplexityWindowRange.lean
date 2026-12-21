import Rule30.ComplexityWindowResponse
import Rule30.ComplexityAges

/-!
A counter with a fixed returned suffix can use a sparse code. If two
outputs differ, the earlier of their two countdown endpoints is enough
to bound the travel distance. This permits count-changing sensors.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Rule30.Complexity
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
namespace Field.Lift.Window
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter

variable {pack : Tape → Tape} {w d j k r i m n l p : Nat} {a b c : Bool}

theorem reach (low : Responds pack w d l a p c)
    (high : Responds pack w d i a m b) (diff : m≠p ∨ b≠c) :
    w≤2*(d+12*min m p)+18 := by
  apply Nat.le_of_not_gt
  intro far
  obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le (show 1≤w by omega)
  obtain ⟨u,e⟩ := Machine.Fixed.launch i a (pack History.clear)
  obtain ⟨v,f⟩ := Machine.Fixed.launch l a (pack History.clear)
  have A := (high (by omega) u e).1
  have B := (low (by omega) v f).1
  rw [Nat.add_comm 1 w,←Nat.add_assoc] at A B
  have U := Machine.Finite.readPair A (min m p) (Nat.min_le_left _ _)
  have V := Machine.Finite.readPair B (min m p) (Nat.min_le_right _ _)
  simp only [←steps_add] at U V
  rw [sameCone (e.trans f.symm) (d+12*min m p+6) w (by omega),
      sameCone (e.trans f.symm) (d+12*min m p+9) w (by omega)] at U
  have q := U.1.symm.trans V.1
  have eq : m=p := by omega
  subst m
  have same := (U.2 (Nat.min_self _)).symm.trans (V.2 (Nat.min_self _))
  exact diff.elim (fun h => h rfl) (fun h => h same)

theorem sparse (stock : Installed pack w r) (later : Placed pack w j k)
    (low : Responds pack w d l a p c) (high : Responds pack w d (i+l) a m b)
    (flip : b≠c) : 12*j<94*(d+12*min m p)+868 := by
  have g := reach low high (.inr flip)
  have f := limit stock later low high (.inr flip)
  omega

def Scan (a : Nat → Nat) (n : Nat) : Prop :=
  ∀q, q<n → ∃ (pack : Tape → Tape) (w r j k d i l m p : Nat) (x y z : Bool),
    a q=12*j ∧ Installed pack w r ∧ Placed pack w j k ∧
    Responds pack w d l x p y ∧ Responds pack w d (i+l) x m z ∧ z≠y ∧
    a q+(d+12*min m p)+10 ≤ a (q+1)

theorem doubling {a : Nat → Nat} (s : Scan a n) (l : 94*m≤n) :
    2^m*(a 0+1) ≤ a n+1 := by
  apply Ages.exponential _ m l
  intro q g
  obtain ⟨_,_,_,_,_,d,_,_,r,t,_,_,_,eq,u,v,p,b,e,cost⟩ := s q g
  apply Ages.charge (duration:=d+12*min r t) _ cost
  rw [eq]
  exact sparse u v p b e

end Field.Lift.Window
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
