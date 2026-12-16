import Rule30.QueueDialMirrorPath
import Rule30.CompassQueueFastFilm

/-! Independent finite suffix checks place both commands at the same absolute taps after the two initial bits have been consumed. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Mirror
open Pulse (Word)
open Fast (Clock)
open Ruler (frame)
local notation "flow" => HiddenTile.Ivy.Fifo.line
set_option maxRecDepth 5200
set_option maxHeartbeats 240000
set_option Elab.async false
open Gong (release)
open DoubleRelay.Bobbin.Track hiding frame
local notation "B" => Penta.Path.begin
local notation "T" => Penta.Path.trace
open Glide (block delay doubled grows early late same next hop)
open Gauge (laps measured push grow)

namespace Trial
open HiddenTile.Ivy.Fifo (config)
def table : CTS.Program := ⟨2,by decide,fun i => if i.val=0 then [true,true] else [false,false]⟩
def input (m : Bool) := [m,!m]
def packed (m : Bool) : Nat := if m then 0x2638e3 else 0x5471c71c
variable (m : Bool)

theorem generated : flow table (input m) 2=[m,m] := by cases m <;> rfl
theorem loading : hide (mask (input m)) (input m)=[false,true] := by cases m <;> rfl
theorem hidden : hide (mask (input m)) (flow table (input m) 2)=[false,false] := by
  cases m <;> rfl

theorem orbit (n : Nat) :
    config table (input true) (4*n+4)=config table (input true) 4 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ]
    rw [show 4*n+4+4=4*n+4+1+1+1+1 by omega]
    conv =>
      lhs
      rw [HiddenTile.Ivy.Fifo.config.succ,HiddenTile.Ivy.Fifo.config.succ,
        HiddenTile.Ivy.Fifo.config.succ,HiddenTile.Ivy.Fifo.config.succ,ih]
    rfl

theorem ending : (∃n,flow table (input m) n=[]) ↔ m=false := by
  cases m
  · exact iff_of_true ⟨4,rfl⟩ rfl
  constructor
  · rintro ⟨n,e⟩
    have g : flow table (input true) (4*n+4)≠[] := by
      rw [HiddenTile.Ivy.Fifo.line,orbit]
      decide
    exact False.elim (Gauge.prior _ _ _ g n (by omega) e)
  intro h;contradiction

set_option maxHeartbeats 1200000
theorem packedTop : Fast.Top (origin (input m)) (-27) (packed m) := by
  intro i
  by_cases h : i<31
  · exact (by decide +kernel : ∀b : Bool,∀k : Fin 31,
      origin (input b) (-27+↑k.val)=(packed b).testBit k.val) m ⟨i,h⟩
  have z : cap (input m)≤3 := by cases m <;> decide
  rw [blank _ _ (by omega),Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le
    (by cases m <;> decide : packed m<2^31) (Nat.pow_le_pow_right (by decide) (by omega)))]

end Trial

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Mirror
