import Rule30.HiddenTileHollyToggleCore
import Rule30.HiddenTileHollyHubGate

/-! Both choices at contact are usable for all eight input words. The
entire unread program survives, with no assumption on the east. -/
namespace Rule30.HiddenTile.Holly.Home.Toggle
open Ivy.Bud (Stored)
open Recurrent (frame)
open Fir (view view_run)
open Routing.Op (readied)
open Rule30.Packet (Has evolve)
open Hub (replace)

structure Contact (x y : Row) (i : Value) : Prop where
  word : Has x (-8) (span i) (shell i)
  base : ∀j : Int,j<0 → run x 2 (j-6)=batch second y j

set_option maxRecDepth 6000
variable {x y : Row} {i : Value}

theorem emit (g : Packet x (gate y) i) :
    Contact (view (run x 141) (-60)) y i := by
  have r : Stored (frame x 10) (batch [338699] (batch second y)) (startWidth i) (startWord i) :=
    route guards.1 g (firstPath i)
  obtain ⟨f,h⟩ := readied (shielded guards.2.1) r.base
  have z : Has (frame x 10) (-19) 19 338699 := f
  have t := Stride.sound (z.append r.word) (toContact i).2
  rw [(toContact i).1] at t
  have e : run (frame x 10) 11=view (run x 141) (-60) := by
    have a : frame x 10=view (run x 130) (-60) := by
      funext j;rw [frame,view];congr 1 <;> omega
    rw [a,view_run,←run_add]
  rw [←e]
  refine ⟨t,fun j l => ?_⟩
  rw [←run_add,show j-6=j+13-19 by omega]
  exact h j l

theorem Contact.pin (g : Contact x y i) : x 2=native i :=
  (g.word 10 (exposes i).1).symm.trans (exposes i).2.2

theorem Contact.changed (g : Contact x y i) (v : Bool) :
    Has (replace x 2 v) (-8) (span i) (inserted i v) := by
  intro k l
  have e := (exposes i).2.1
  have a := bits i v ⟨k,by omega⟩
  change (inserted i v).testBit k=(if k=10 then v else (shell i).testBit k) at a
  simp only [a,replace,show -8+(k:Int)=2 ↔ k=10 by omega,g.word _ l]

theorem Contact.restore (g : Contact x y i) (v : Bool) :
    Stored (view (run (replace x 2 v) 2) (-6)) (batch second y)
      (span i-4) (evolve (inserted i v) 2) := by
  refine ⟨fun j l => ?_,?_⟩
  · rw [view,Int.add_comm,show j+(-6)=j-6 by omega,←g.base j l]
    apply light_cone
    intro k _ b
    exact if_neg (by omega)
  have a := (g.changed v).after (m:=span i-4) 2 (by have := (exposes i).1;omega)
  intro k l
  rw [a _ l,view]
  congr 1
  omega

theorem Contact.read (g : Contact x y i) (v : Bool) :
    Packet (view (run (replace x 2 v) 93) (-48)) y (target i v) := by
  have a := route guards.2.2 (g.restore v) (secondPath i v)
  have e : frame (view (run (replace x 2 v) 2) (-6)) second.length=
      view (run (replace x 2 v) 93) (-48) := by
    funext j;rw [frame,view_run,←run_add,view,view,show second.length=7 by decide]
    congr 1 <;> omega
  rwa [e] at a

end Rule30.HiddenTile.Holly.Home.Toggle
