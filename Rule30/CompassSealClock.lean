import Rule30.CompassSealExample

/-!
The bit used by Seal can be calculated by a thirteen-state clock.
It is physically updated by Rule 30, but it lies entirely inside
the periodic exterior, even on rows the history check accepts.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Seal.Clock
open Pulse (Word)
open Plan (Target)
open Ruler (frame)
open HeadPilot (tail)

def stripe (s : Nat) (i : Int) := tail (9 + 110*(32*(s:Int)+1+i-9))

theorem repeatAt (s : Nat) (i : Int) :
    stripe s (i+13)=stripe s i := by
  unfold stripe tail
  rw [show (9+110*(32*(s:Int)+1+(i+13)-9)-7)%143 =
      (9+110*(32*(s:Int)+1+i-9)-7)%143 by omega]

theorem copied (s : Nat) (i : Int) :
    stripe s (i+143)=stripe s i := by
  unfold stripe tail
  rw [show (9+110*(32*(s:Int)+1+(i+143)-9)-7)%143 =
      (9+110*(32*(s:Int)+1+i-9)-7)%143 by omega]

theorem gate (s t : Nat) : run (HeadPilot.live s) t (right t+3)=stripe s (right t+3) := by
  rw [show right t+3=9+(t:Int) by unfold right;omega]
  change frame (HeadPilot.live s) t 9=_
  rw [HeadPilot.live,←Ruler.add,HeadPilot.rotate _ _ (by decide),stripe]
  congr 1
  omega

theorem raw (p : Target) (w : Word) (t : Nat) :
    run (Bell.input p w) t (right t+3)=stripe (initial p w) (right t+3) := by
  rw [board,gate]

theorem periodic (p : Target) (w : Word) (t : Nat) :
    run (Bell.input p w) (t+13) (right (t+13)+3)=run (Bell.input p w) t (right t+3) := by
  rw [raw,raw,show right (t+13)+3=right t+3+13 by unfold right;omega,repeatAt]

theorem independent (s : Nat) (i : Int) :
    stripe s i=stripe 0 (i+32*(s:Int)) := by
  unfold stripe
  congr 1
  omega

end Rule30.Rotor.Front.Pair.Compass.Seal.Clock
