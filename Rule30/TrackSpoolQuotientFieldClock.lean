import Rule30.TrackSpoolQuotientFieldCheck
import Rule30.Odometer

/-!
The signal and gate clocks are explicit functions of one within-block
address. Their definitions do not inspect the input or output bit.
-/
namespace Rule30.TrackSpool.Quotient.Field
open Plan.Packed (ones ones_bit)
open Ruler (frame)

def lane (b : Bool) := (route b).after (8-delay b)
def atTick (b : Bool) (t : Nat) := (lane b).after t

def seen (i t : Nat) := (lit (atTick false t) (atTick true t)).testBit i
def first (i : Nat) := Odometer.first (seen i) 1780
def low (i t : Nat) := decide (first i≤t) && (off (atTick false t) (atTick true t)).testBit i
def second (i : Nat) := Odometer.first (low i) 1780
def signal (i : Nat) := 8+first i
def gate (i : Nat) := 8+second i

theorem pick {v : Nat → Bool} {j k : Nat} (h : v j=true) (l : j≤k) :
    Odometer.first v k≤j ∧ v (Odometer.first v k)=true := by
  obtain ⟨d,e,f⟩ := Odometer.first_spec v k
  have g : Odometer.first v k≤j := by
    apply Nat.le_of_not_gt
    intro q
    have r : v j=false := e _ q
    rw [h] at r
    contradiction
  refine ⟨g,?_⟩
  by_cases p : v (Odometer.first v k)=false
  · have := f p
    rw [show Odometer.first v k=j by omega]
    exact h
  cases r : v (Odometer.first v k) <;> simp_all

theorem clocks (i : Nat) (l : i<2388) :
    first i≤second i ∧ second i≤1780 ∧
    Lit (atTick false (first i)) (atTick true (first i)) i ∧
    Off (atTick false (second i)) (atTick true (second i)) i := by
  have g := congrArg (fun a : Nat => a.testBit i) covered
  simp only [Nat.testBit_and,ones_bit,decide_eq_true l,Bool.and_true] at g
  obtain ⟨t,s,p,h,r,u⟩ := witness g
  change Lit (atTick false t) (atTick true t) i at r
  change Off (atTick false s) (atTick true s) i at u
  obtain ⟨d,e,j,k⟩ := r
  obtain ⟨a,b,c,f⟩ := u
  have m : seen i t=true := by
    simp [seen,lit,Nat.testBit_and,Nat.testBit_xor,j,k,ones_bit]
    omega
  obtain ⟨pt,g₁⟩ := pick m (show t≤1780 by omega)
  change first i≤t at pt
  have m : low i s=true := by
    have small : i<min (atTick false s).width (atTick true s).width-1 := by omega
    simp [low,show first i≤s by omega,off,Nat.testBit_and,Nat.testBit_xor,Nat.testBit_or,
      Nat.testBit_shiftRight,Nat.add_comm 1 i,c,f,ones_bit,small]
  obtain ⟨ps,g₂⟩ := pick m (show s≤1780 by omega)
  change second i≤s at ps
  rw [low,Bool.and_eq_true,decide_eq_true_eq] at g₂
  exact ⟨g₂.1,by omega,has_lit g₁,has_off g₂.2⟩

theorem bounds (i : Nat) (l : i<2388) : signal i≤gate i ∧ gate i≤1788 := by
  obtain ⟨a,b,_⟩ := clocks i l
  unfold signal gate
  omega

theorem sample (i : Nat) (l : i<2388) (b : Bool) :
    i<(atTick b (first i)).width ∧ (atTick b (first i)).word.testBit i=b ∧
    i+1<(atTick b (second i)).width ∧ (atTick b (second i)).word.testBit (i+1)=false := by
  obtain ⟨_,_,⟨d,e,j,k⟩,⟨a,g,c,f⟩⟩ := clocks i l
  cases b
  · exact ⟨d,j,a,c⟩
  exact ⟨e,k,g,f⟩

end Rule30.TrackSpool.Quotient.Field
