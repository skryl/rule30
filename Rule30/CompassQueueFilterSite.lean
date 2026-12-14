import Rule30.CompassQueueFilterJump
import Rule30.CompassQueueFilterPilot
import Rule30.CompassRingWindow

/-!
The original marked pilot at absolute site zero. Two opposite answers
share a 31-bit temporal word. Its first 30 bits still allow a live
three-state path. The last reading eliminates all remaining lanes.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Queue.Filter
open Ruler (frame)
open Plan (pilot)
open Quad.Compact (Suffix)
open Plan.Packed (update)

def raw := (panel pilot.prog).e.seed
def stored (x : Nat) := (67239 <<< 30) + x
def stage (k x : Nat) := Suffix (frame raw (k*2^19)) (-30) (stored x)

set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

private theorem hop {n x y : Nat} (h : stage n x) (a : stored x < 2^47)
    (b : stored y < 2^47) (ok : Jump.tests 19 47 (stored x) (stored y) 47 = true) :
    stage (n+1) y := by
  rw [stage,Nat.succ_mul,Ruler.add]
  exact Jump.sound h a b ok

private theorem start : stage 0 0 := by
  rw [stage,Nat.zero_mul,Ruler.origin]
  exact pilot_raw 30

private theorem one : stage 1 66 :=
  hop start (by decide) (by decide) (by decide +kernel)
private theorem two : stage 2 12 :=
  hop one (by decide) (by decide) (by decide +kernel)
private theorem three : stage 3 74 :=
  hop two (by decide) (by decide) (by decide +kernel)
private theorem four : stage 4 4 :=
  hop three (by decide) (by decide) (by decide +kernel)
private theorem five : stage 5 70 :=
  hop four (by decide) (by decide) (by decide +kernel)

/-- At four periods the 44 high bits have returned. Three further
doublings give a return on the whole 47-bit strip. -/
theorem pilot_back : ∀ i≥(-30:Int), frame raw (32*2^19) i=raw i := by
  have high : ∀ i≥(-27:Int), frame raw (4*2^19) i=raw i := by
    intro i hi
    have e := congrArg (fun z => Nat.testBit z (i+27).toNat)
      (show stored 4 >>> 3 = stored 0 >>> 3 by decide +kernel)
    dsimp only at e
    have z : Suffix raw (-30) (stored 0) := pilot_raw 30
    have v : Suffix (frame raw (4*2^19)) (-30) (stored 4) := four
    rw [Nat.testBit_shiftRight,Nat.testBit_shiftRight,v,z,
      show (-30:Int)+↑(3+(i+27).toNat)=i by omega] at e
    exact e
  exact Ring.Window.twice (Ring.Window.twice (Ring.Window.twice high))

private theorem late (n : Nat) :
    ∀ i≥(-30:Int), frame raw ((32*2^19)*n) i=raw i := by
  induction n with
  | zero => simp [Ruler.origin]
  | succ n ih =>
    rw [Nat.mul_succ,Ruler.add]
    intro i hi
    exact (Ruler.same ih _ _ hi).trans (pilot_back _ hi)

theorem pilot_sample (n : Nat) :
    Suffix (frame raw ((32*2^19)*n+(5*2^19+1))) (-30) (update 1 (stored 70)) := by
  intro i
  have h : Suffix (frame raw (5*2^19+1)) (-30) (update 1 (stored 70)) := by
    rw [Ruler.add]
    exact after five 1
  rw [Ruler.add,Ruler.same (late n) _ _ (by omega)]
  exact h _

theorem sampled_zero :
    Suffix ((code pilot.prog).row [false]) (-30) (update 1 (stored 70)) := by
  rw [encoded,prepared,stamp,pilot_clock,formula,
    show 524288*(2^0*(body [false]+1))+1 = 32*2^19*0+(5*2^19+1) by decide +kernel]
  exact pilot_sample 0

theorem sampled_mark :
    Suffix ((code pilot.prog).row [false,false,true]) (-30) (update 1 (stored 70)) := by
  rw [encoded,prepared,stamp,pilot_clock,formula,
    show 524288*(2^0*(body [false,false,true]+1))+1 =
      32*2^19*13+(5*2^19+1) by decide +kernel]
  exact pilot_sample 13

theorem pilot_word :
    Three.common [line (update 1 (stored 70)) 30 30] ≠ 0 ∧
    Three.common [line (update 1 (stored 70)) 30 31] = 0 := by decide +kernel

/-- No uncalibrated three-state detector reading site zero can be
exact for the original marked Queue pilot. -/
theorem pilot_zero (m : Three.M) :
    ¬m.Exact (Mark pilot) (fun w => column ((code pilot.prog).row w) 0) := by
  have h : Mark pilot [false,false,true] := ⟨2,rfl,rfl⟩
  exact pair h (zero_quiet pilot 1) sampled_mark sampled_zero 30 31
    (by decide) pilot_word.2 m

end Rule30.Rotor.Front.Pair.Compass.Queue.Filter
