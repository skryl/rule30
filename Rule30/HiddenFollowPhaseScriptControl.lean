import Rule30.HiddenFollowPhaseScriptOrbit

/-!
Assigning only the register cell at an instruction boundary
has exactly the expected effect on the remainder of the program.
This intervention is separate from the ordinary autonomous writes.
-/
namespace Rule30.HiddenFollow.Phase.Script
open HiddenTile HiddenTile.Relay
open Ruler (frame)

theorem Live.assign {x : Row} {j : Int} {d : Bool} {v : List Symbol}
    (h : Live x j d v) (b : Bool) : Live (put x (j+519) b) j b v := by
  refine ⟨h.1.write b,h.2.congr ?_⟩
  intro i l
  rw [put,if_neg (by omega)]

private theorem edit (x : Row) (n : Nat) (b : Bool) :
    put (frame x (time n)) (-2931-124176*↑n+519) b=
      Fir.view (put (run x (time n)) (site n) b) (time n) := by
  funext i
  rw [put,frame,Fir.view,put,Int.add_comm i]
  unfold time site
  split <;> split <;> first | rfl | omega

theorem causal (a b c d : Bool) (u v w : List Op) :
    let x := load a b c (u++(v++w))
    let y := put (run x (time u.length)) (site u.length) d
    run y (92352*v.length) (site (u.length+v.length))=eval d v := by
  have z := (orbit a b c u (v++w)).2.2.1
  have e := z.assign d
  rw [edit] at e
  have g := e.run.1.raw
  rw [Tap.plane,Fir.view,frame,
    show (↑(time u.length):Int)+(-2931-124176*↑u.length-124176*↑v.length+519)+↑(92352*v.length:Nat)
      =site (u.length+v.length) by unfold time site;omega] at g
  exact g

end Rule30.HiddenFollow.Phase.Script
