import Rule30.QueueDialQuadrantWindow

/-! One retry index for the first block of 143, then a constant spacing. Choosing it requires only the rank and static ray calibration. -/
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


variable (p : CTS.Program) (w : Word) (n : Nat)

def first :=
  200+Bearing.choose (Bearing.step p w n)
      (1+↑(delay p w n 200)-Bearing.edge (Bearing.ray p w n))

def pick (m : Nat) := first p w n+143*m

def cadence := 143*2^Bearing.step p w n
def beat (m : Nat) := atTime p w n (pick p w n m)
def point (m : Nat) := atCell p w n (pick p w n m)
def read (m : Nat) := run (bed p w) (beat p w n m) (point p w n m)

theorem limits (m : Nat) : 200+143*m≤pick p w n m ∧ pick p w n m<200+143*(m+1) := by
  have u := (Bearing.bounded (Bearing.step p w n)
      (1+↑(delay p w n 200)-Bearing.edge (Bearing.ray p w n))).1
  unfold pick first;omega

theorem pace (m : Nat) :
    beat p w n m=instant p w n+delay p w n (first p w n)+cadence p w n*m := by
  rw [beat,atTime,pick,advance,cadence,←Nat.add_assoc,Nat.mul_assoc 143,
    Nat.mul_left_comm _ 143]

theorem phase (m : Nat) : (↑(beat p w n m):Int)%143=Bearing.edge (Bearing.ray p w n) := by
  have u := (Bearing.bounded (Bearing.step p w n)
      (1+↑(delay p w n 200)-Bearing.edge (Bearing.ray p w n))).2
  have z := synchrony p w n
  have r : (Bearing.edge (Bearing.ray p w n))%143=Bearing.edge (Bearing.ray p w n) :=
    Int.emod_emod ..
  rw [pace,first,advance,cadence,Nat.mul_assoc 143]
  omega

theorem angle (m : Nat) : Bearing.angle (point p w n m) (beat p w n m)=92 :=
  (Bearing.aligned _ _).mpr (phase p w n m)

theorem ordinal {a b : Nat} (l : a<b) : beat p w n a<beat p w n b :=
  increasing p w n (by unfold pick;omega)

theorem active (l : flow p w n≠[]) (m : Nat) (h : m<count n) :
    instant p w n<beat p w n m ∧ beat p w n m<instant p w (n+1) :=
  inside p w n _ l (by have := limits p w n m;omega)

theorem reads (l : flow p w n≠[]) (m : Nat) : read p w n m=true ↔
    (flow p w n).head?=some true := raw p w n _ l

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Quadrant
