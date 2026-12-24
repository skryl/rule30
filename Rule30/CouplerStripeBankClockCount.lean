import Rule30.CouplerStripeBankClockChart
import Rule30.CouplerStripeBankClockInput

/-! The common phase encoding counts immediately. Even when arbitrarily many higher bits have been separately loaded, the first three bits add one every four ticks from time zero. -/
namespace Rule30.WriteChain.Bank.ClockLoad
open Carrier (Agree ray background)
open Strip.Head.Train.Compare.Order.Bridge.Bank
open Degree (Word Table atWord observe block)
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

theorem firstDate {n : Nat} (l : 2≤n) (w : Word) : 16*214124≤date n w := by
  have r : rank seed 2=214124 := third
  have a := settled defect l
  have e : ready seed 2=3425968 := by rw [ready,r];rfl
  have g : 16≤span n := Nat.mul_le_mul_left 4 (Nat.pow_le_pow_right (by decide : 0<2) l)
  have d := (placed n w).1
  omega

theorem immediate {n : Nat} (l : 2≤n) (w : Word) (k : Nat) :
    let y := ray (encode n w) (4*k)
    let z := ray (encode n w) (4*k+4)
    z 30=(!y 30) ∧ z 118=(y 118 ^^ y 30) ∧ z 214124=(y 214124 ^^ (y 30 && y 118)) := by
  have b := firstDate l w
  have v := congruent n w
  have a := literalCount defect (t:=date n w+4*k) (by omega) (by omega)
  obtain ⟨i,j,h⟩ := coordinates defect
  dsimp only [observe] at a
  rw [i,j,h] at a
  dsimp only [encode]
  rw [sameRun,sameRun,←Nat.add_assoc]
  exact a

end Rule30.WriteChain.Bank.ClockLoad
