import Rule30.CopperBellowsOrder

/-! Exact age factors on genuine high commands in the 40-command latch, with arbitrary long appendant. -/
namespace Rule30.Copper.Bellows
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

open Track.Latch (seed)

def growth (i : Nat) := if i=0 then 11 else if i=10 then 8 else if i=20 then 12 else 7

def weight (P : Word) (i : Nat) :=
  2*body (iterateSource CTS.next (seed P) i).tape+5

def sample (i : Nat) := iterateSource CTS.next (seed []) i

set_option maxHeartbeats 3200000 in
private theorem protectedSteps :
    ∀i : Fin 40,(sample i.val).tape.head?=some true → (sample i.val).phase.val≠5 := by
  decide +kernel

private theorem lift (P : Word) (i : Nat) (l : i≤40) :
    iterateSource CTS.next (seed P) i=Chant.lift P (sample i) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Code.plus,ih (by omega)]
    unfold sample
    rw [Code.plus]
    exact Chant.stableStep P _ (protectedSteps ⟨i,l⟩)

private theorem fixed (P : Word) (i : Nat) (l : i≤40) :
    weight P i=weight [] i := by rw [weight,lift P i l];rfl

set_option maxHeartbeats 3000000 in
private theorem factors :
    2^11*weight [] 0≤2*weight [] 1 ∧ 2^8*weight [] 10≤2*weight [] 11 ∧
    2^12*weight [] 20≤2*weight [] 21 ∧ 2^7*weight [] 34≤2*weight [] 35 := by
  decide +kernel

theorem factor (P : Word) (i : Nat) (l : i<40) (g : High (seed P) i) :
    2^growth i * weight P i ≤ 2*weight P (i+1) := by
  rw [Track.Latch.high_iff,Nat.mod_eq_of_lt l] at g
  rw [fixed P i (by omega),fixed P (i+1) l]
  rcases g with rfl|rfl|rfl|rfl
  · exact factors.1
  · exact factors.2.1
  · exact factors.2.2.1
  exact factors.2.2.2

theorem highBound (P : Word) (j i : Nat) (l : i<40) (g : High (seed P) i) :
    2^growth i * age (j+i) (iterateSource CTS.next (seed P) i).tape ≤
      age (j+i+1) (iterateSource CTS.next (seed P) (i+1)).tape := by
  have a := Nat.mul_le_mul_left (2^(j+i)) (factor P i l g)
  rw [Nat.mul_left_comm,←Nat.mul_assoc _ 2 (weight P (i+1)),←Nat.pow_succ] at a
  exact a

theorem periodBound (P : Word) (j : Nat) :
    2^40*age j (seed P).tape=age (j+40) (iterateSource CTS.next (seed P) 40).tape := by
  rw [Track.Latch.forty,age,age,Nat.add_comm j,Nat.pow_add,Nat.mul_assoc]

end Rule30.Copper.Bellows
