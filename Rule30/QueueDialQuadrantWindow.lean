import Rule30.QueueDialQuadrantHead

/-! An exponentially growing block of retries lies strictly inside each physical command. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Quadrant
open Pulse (Word)
open Fast (Clock)
open Ruler (frame)
local notation "flow" => HiddenTile.Ivy.Fifo.line
open Flare (bit)
set_option maxRecDepth 3600
set_option maxHeartbeats 230000
set_option Elab.async false
local notation "meter" => Bearing.clock
local notation "bed" => Bearing.seed


variable (p : CTS.Program) (w : Word) (n k : Nat)

theorem formula :
    interval p w n k=count n*(3+2*(Bearing.bias (meter p w) n).toNat+8*k) := by
  rw [interval,Bearing.wait,skip,if_neg (by decide),count,Nat.pow_add 2 (3*n) 3,
    show 2^3=8 from rfl,Nat.pow_succ]
  simp only [Nat.mul_add,Nat.mul_assoc]
  cases Bearing.bias (meter p w) n <;> simp <;> omega

theorem positive : 0<interval p w n k := by
  rw [formula]
  exact Nat.mul_pos (many n) (by omega)

theorem available (z : k<200+143*count n) : interval p w n k<span n := by
  rw [formula,span]
  apply Nat.mul_lt_mul_of_pos_left _ (many _)
  have := many n
  cases Bearing.bias (meter p w) n <;> simp <;> omega

theorem inside (l : flow p w n≠[]) (z : k<200+143*count n) :
    instant p w n<atTime p w n k ∧ atTime p w n k<instant p w (n+1) := by
  refine ⟨Nat.lt_add_of_pos_right (Nat.mul_pos (meter p w).positive (positive ..)),?_⟩
  have u := available p w n k z
  have v := increase p w n l
  rw [atTime,delay,instant,instant,Nat.add_assoc,←Nat.mul_add]
  exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left (by omega) (meter p w).positive) _

theorem increasing {a b : Nat} (l : a<b) : atTime p w n a<atTime p w n b := by
  rw [atTime,atTime,delay,delay,interval,interval]
  exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left
    (Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left l (Nat.two_pow_pos _)) _)
    (meter p w).positive) _

theorem advance (a : Nat) :
    delay p w n (a+k)=delay p w n a+2^Bearing.step p w n*k := by
  rw [delay,delay,interval,interval,Nat.mul_add _ a k,←Nat.add_assoc,Nat.mul_add _ _ (_*k),
    Bearing.step,Nat.pow_add 2 (Bearing.level p w),←Bearing.power,Nat.mul_assoc]
  rfl

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Quadrant
