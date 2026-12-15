import Rule30.CompassBellSignal

/-!
The first command writes a one. The next consumes that same one
at a marked empty appendant. Both the packed and fixed-table
versions are checked, including the large program-dependent delay.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Bell
open Plan (Target)
open HeadPilot (q)
open Ruler (frame)

def four : Target where
  prog := ⟨4,by decide,fun i => if i.val=0 then [true] else []⟩
  mark := ⟨1,by decide⟩
  width := 2
  expands := by decide
  fits := by intro i;dsimp;split <;> decide

theorem dates :
    program four=69199 ∧ launch four 0 0 [true]=807 ∧
    launch four (program four) 0 [true]=115147943 ∧
    32*elapsed four 0 0 true []=1671968 ∧
    32*elapsed four (program four) 0 true []=232138298144 := by
  decide +kernel

theorem second (z : Nat) :
    atTime ((code four z).row [true]) (32*elapsed four z 0 true [])=true := by
  rw [←physical,encoded]
  change gate (q.after _ (elapsed four z 0 true []))=true
  rw [result,pulse]
  exact ⟨rfl,rfl⟩

theorem generated :
    atTime ((code four 0).row [true]) 1671968=true ∧
    atTime (input four [true]) 232138298144=true := by
  rw [←dates.2.2.2.1,←dates.2.2.2.2]
  exact ⟨second 0,second (program four)⟩

theorem early :
    atTime ((code four 0).row []) 96=true ∧
      ¬Halts CTS.next four.marked (CTS.initial four.prog []) := by
  refine ⟨?_,unmarked four⟩
  rw [←physical,encoded,show 96=32*3 from rfl,row,HeadPilot.advance]
  exact copy _ (by decide +kernel)

end Rule30.Rotor.Front.Pair.Compass.Bell
