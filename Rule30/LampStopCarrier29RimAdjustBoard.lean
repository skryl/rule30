import Rule30.LampStopCarrier29RimAdjustSeen
import Rule30.LampStopCarrier29RimAdjustBoost0
import Rule30.LampStopCarrier29RimAdjustBoost1
import Rule30.LampStopCarrier29RimAdjustCase00
import Rule30.LampStopCarrier29RimAdjustCase01
import Rule30.LampStopCarrier29RimAdjustCase10
import Rule30.LampStopCarrier29RimAdjustCase11

/-! The command adds one precisely on an odd count when enabled. The two
templates have the same dimensions and differ only in a 328-ray entry.
The corrected magnitude and low bit travel together on the next clock. -/
namespace Rule30.LampStop.Carrier29.Rim
open RingScan Carry
open Ruler (frame)
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel
open Grid.Revisit.Visit
open Quad.Pulse.Beat.Toggle (trit Shows)
open Quad.Pulse.Beat.Toggle.Meet

set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 2048

namespace Adjust
open Field.Crystal (film Piece)
open Rearm (Machine West)
open Output (Script)

variable {x : Row} {n k T : Nat} {d b : Bool} {s : RingScan.Tape}

theorem boosts (q : Nat) (b : Bool) :
    Piece (film source q (start b)) (film bridge (q+58) (boosted b)) 5005 amplifier := by
  cases b
  · exact checkedBoost0 _
  exact checkedBoost1 _

theorem controls (q : Nat) (d b : Bool) :
    Piece (film bridge q (boosted b))
      (film terminal (q+(37+(d && b).toNat)) (finish d b)) 2784 (plate d) := by
  cases d <;> cases b
  · exact checkedCase00 _
  · exact checkedCase01 _
  · exact checkedCase10 _
  exact checkedCase11 _

theorem controlled (a : Machine x n k (mount d s)) :
    Edge x (n+7789) 1 (5567+58*high d k) (burst (low d k)) ∧
    West x (n+7789)=s :=
  emit a (boosts _ _) (controls _ _ _)

theorem fixed (s : RingScan.Tape) (i : Nat) (l : i<5005 ∨ 5333≤i) :
    mount false s i=mount true s i := by
  unfold mount Rec.concat
  split
  · rfl
  next h =>
    split
    · obtain ⟨j,e⟩ := Nat.exists_eq_add_of_le (show 328≤i-5005 by omega)
      rw [e,←Nat.testBit_shiftRight,←Nat.testBit_shiftRight,
        show plate false >>> 328=plate true >>> 328 by decide]
    rfl

theorem launched (a : Machine x n k (mount d (field 1))) :
    Wave x (n+7789) 1 (5567+58*high d k) (low d k) ∧ Stock x (n+7789) 1 := by
  obtain ⟨h,e⟩ := controlled a
  exact ⟨follow h (by omega) (stock e),stock e⟩

theorem heard (a : Machine (frame x T) n (140*k+b.toNat) (mount d (field 1))) :
    Sighting (target x n T) (deadline T k d b) (12*(d && b).toNat) b :=
  listen (launched a).1 (controlled a).2

def load (w : List Bool) (u : Script) (d : Bool) :=
  Rearm.arm w (u.install (mount d (field 1)))

theorem installed (w : List Bool) (u : Script) (d : Bool) :
    Machine (frame (load w u d) (Output.time w u)) (Output.cut w u) (Output.value w u) (mount d (field 1)) := by
  rw [Output.time,Ruler.add]
  exact u.run (Rearm.arm_read _ _)

theorem downstream (w : List Bool) (u : Script) (d : Bool) :
    Wave (frame (load w u d) (Output.time w u)) (Output.cut w u+7789) 1
      (5567+58*high d (Output.value w u)) (low d (Output.value w u)) :=
  (launched (installed w u d)).1

def word (w : List Bool) (b : Bool) := copies 140 w ++ [b]
def row (w : List Bool) (d b : Bool) :=
  target (load (word w b) Rearm.Select.empty d) (port (word w b)) (Fan.base (word w b))

theorem stationary (w : List Bool) (d b : Bool) :
    Sighting (row w d b) (deadline (6+488*(140*w.length+1)) (w.count true) d b)
      (12*(d && b).toNat) b := by
  have g : Machine (frame (load (word w b) Rearm.Select.empty d) (Fan.base (word w b)))
      (port (word w b)) ((word w b).count true) (mount d (field 1)) :=
    Rearm.arm_read _ _
  have h : (word w b).count true=140*w.count true+b.toNat := by
    rw [word,List.count_append,tally];cases b <;> rfl
  rw [h] at g
  have e := heard g
  have f : Fan.base (word w b)=6+488*(140*w.length+1) := by rw [Fan.base,word,List.length_append,width];rfl
  rw [←f]
  exact e

end Adjust
end Rule30.LampStop.Carrier29.Rim
