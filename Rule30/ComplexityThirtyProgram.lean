import Rule30.ComplexityThirtyActive
import Rule30.ComplexityDriftMachine

/-! The steering table has 59 slots. Zero is the only hot slot, and
the two-credit mechanism in the general machine is replaced here by
a fixed 31-pulse offset. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan

namespace Field.Pair.Prime
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

set_option Elab.async false
set_option maxHeartbeats 48000000
set_option maxRecDepth 2400
set_option exponentiation.threshold 65536

namespace Thirty
open Horizon

def sensor : Rule30.Complexity.Sweep.Drift.Sensor := ⟨30252,45384,setup⟩

theorem table : ∀i : Fin 59,
    held i.val+Wave.Balance.extra 9 126 (port i.val)=
      (if i.val=0 then 5 else pos (i.val-1)+31) ∧
    Wave.Balance.signal (port i.val)=decide (pos i.val=0) := by decide +kernel

def Checks := ∀i : Fin 59, verify i.val=true

theorem used (checks : Checks) (i : Nat) (h : i<59) :
    sensor.Gives (pos i) (if i=0 then 5 else pos (i-1)+31) := by
  intro x s n hn input load
  have z := stage ⟨i,h⟩ (checks _) hn input load
  rw [(table ⟨i,h⟩).1,(table ⟨i,h⟩).2] at z
  exact z

end Thirty
end Field.Pair.Prime
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel

namespace Rule30.Complexity.Sweep.Drift
open ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel.Field.Pair.Prime.Thirty
variable {α : Type}
set_option Elab.async false
set_option maxHeartbeats 2400000

def thirtyCode : Chain 30 where
  p := pos
  shift := 31
  first := 5
  bound := 948
  zero := rfl
  test i h := by
    have a : ∀j : Fin 59,pos j.val=0 ↔ j.val=0 := by decide +kernel
    exact a ⟨i,h⟩
  positive := by decide
  start := by decide
  upper i h := by
    have a : ∀j : Fin 59,pos j.val+31≤948 := by decide +kernel
    exact a ⟨i,h⟩

theorem thirtyWorks_of (checks : Checks) (α : Type) : sensor.Works (thirtyCode.scan α) := by
  apply sensor.sparse
  intro i hi
  cases i with
  | zero => exact used checks 0 hi
  | succ i =>
    intro x s j q h a
    have e := used checks (i+1) hi q h a
    rw [if_neg (by omega),Nat.add_sub_cancel] at e
    exact e

theorem thirty_of (checks : Checks) (w : List (Layer α 30)) (v : α → Bool) :
    Rule30.run (sensor.window (thirtyCode.scan α) v (order w)) (207832320*w.length+13)
      (-95607480*(w.length:Int)-13) = decide ((evaluate v w 0).val=0) := by
  have t : sensor.time (thirtyCode.scan α) (order w)=207832320*w.length+13 := by
    rw [(sensor.cost _ w).1]
    change (30252+3636*1897)*(w.length*30)+13=_
    omega
  have y : sensor.ray (thirtyCode.scan α) (order w)=303439800*w.length+26 := by
    rw [(sensor.cost _ w).2]
    change 16+(45384+5308*1897)*(w.length*30)+10=_
    omega
  have e := sensor.program _ v (thirtyWorks_of checks α) w (by decide)
  rw [Sensor.site,t,y,show (↑(207832320*w.length+13:Nat)-↑(303439800*w.length+26:Nat):Int)=
    -95607480*(w.length:Int)-13 by omega] at e
  exact e

end Rule30.Complexity.Sweep.Drift
