import Rule30.QueueDialCollisionClock
import Rule30.CompassQueueFastFilm

/-! Determine the exact gap between both old physical high bits.
The finite powers use the checked temporal-column solver. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Collision
open Pulse (Word)
open Fast (Clock)
open Ruler (frame)
open Flare.Focus.Path (state live plus)
open Binary (age elapsed)
open Tower.Sentry.Canal hiding first
open Repetition
set_option maxRecDepth 4096

open Watched.Control.Motion.Vault (Ray.walk)
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000

theorem cap : Fast.Top q.base (-28) 0x866c4e4c4e := by
  intro i
  by_cases l : i<40
  · exact (show ∀i : Fin 40,q.base (-28+↑i.val)=(0x866c4e4c4e:Nat).testBit i.val
      by decide +kernel) ⟨i,l⟩
  rw [q.north _ (by change (12:Int)≤_;omega)]
  exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 0x866c4e4c4e<2^40)
    (Nat.pow_le_pow_right (by decide) (by omega)))).symm

theorem tickSize : period=512 := by
  have x : Nat.log2 6<3 := (Nat.log2_lt (by decide : 6≠0)).mpr (by decide)
  have y : ¬Nat.log2 6<2 := fun h => (by decide : ¬6<2^2)
    ((Nat.log2_lt (by decide : 6≠0)).mp h)
  change 2^(Nat.log2 6+1+6)=512
  rw [show Nat.log2 6=2 by omega]

theorem level : ray= -28 := by
  have g : Ray.walk 0x866c4e4c4e 32768=0x866c4e4c4e ^^^ 1 :=
    Fast.Film.verify (w:=40) (n:=16) (by decide +kernel)
  have e := q.clock.change 6
  rw [Fast.Clock.row,show q.clock.P*2^6=32768 by change period*_=_;rw [tickSize]] at e
  exact e.unique (cap.changed g)

def edge (b : Bool) : Nat := if b then 0x43362726278 else 0x43362726270

theorem laneTop (b : Bool) : Fast.Top (Copper.Dart.lane sample b) (-3) (edge b) := by
  have z (i : Int) : sample.x i=q.base (-28+i) := by change q.base (ray+i)=_;rw [level]
  intro i
  by_cases l : i<43
  · have e : ∀ b : Bool, ∀i : Fin 43,
        (if 0<(-3:Int)+↑i.val then q.base (-28+(-3+↑i.val))
         else if (-3:Int)+↑i.val=0 then b else false)=(edge b).testBit i.val :=
      by decide +kernel
    rw [Copper.Dart.lane,z]
    exact e b ⟨i,l⟩
  rw [Copper.Dart.lane,if_pos (by omega),z,
    q.north _ (by change (12:Int)≤_;omega)]
  exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by cases b <;> decide : edge b<2^43)
    (Nat.pow_le_pow_right (by decide) (by omega)))).symm

theorem distance (b : Bool) : Copper.Dart.distance sample b=3 := by
  have e : Ray.walk (edge b) 65536=edge b ^^^ 1 := by
    cases b <;> exact Fast.Film.verify (w:=43) (n:=17) (by decide +kernel)
  have h := (Copper.Dart.nextRay sample b).2.2
  rw [show sample.period+sample.period=65536 by change period*2^6+period*2^6=_;rw [tickSize]] at h
  have g := h.unique ((laneTop b).changed e)
  omega

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Collision
