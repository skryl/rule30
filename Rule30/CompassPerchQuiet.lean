import Rule30.CompassPerchPulse

/-!
Every two ticks the full wall is a translate of its initial state.
Checking the two intermediate phases excludes both raw markers
at every site and at every tick.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Perch

open Ruler (frame)

set_option maxHeartbeats 3000000 in
theorem wallDown (d : Fin 155) :
    down (wall d.val) 0=false ∧ down (frame (wall d.val) 1) 0=false := by
  decide +revert +kernel

theorem quiet (d j : Int) (t : Nat) :
    across (frame (wall d) t) j=false ∧ down (frame (wall d) t) j=false := by
  let a := d+29*↑(t/2)
  let b : Fin 155 := ⟨((a-j)%155).toNat,by omega⟩
  have y : (a-j)%155=↑b.val := by unfold b;dsimp;omega
  have g (x : Row) : across (translate x j) 0=across x j ∧
      down (translate x j) 0=down x j := by
    simp only [across,down,translated,translate,Int.add_zero,Int.zero_add, and_self]
  rw [←(g _).1,←(g _).2,slide]
  rcases show t=2*(t/2) ∨ t=2*(t/2)+1 by omega with h|h
  · rw [h,←slide,advance,moved,y]
    exact ⟨(wallAcross b).1,(wallDown b).1⟩
  rw [h,Ruler.add,←slide,advance,moved,y]
  exact ⟨(wallAcross b).2,(wallDown b).2⟩

end Rule30.Rotor.Front.Pair.Compass.Perch
