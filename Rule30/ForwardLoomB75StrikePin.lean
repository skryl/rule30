import Rule30.ForwardLoomB75StrikeChart

namespace Rule30.ForwardLoom.B75.Strike
open Rule30.HiddenTile
open Rule30.HiddenTile.Holly
open Rule30.HiddenTile.Holly.Home.Nine
open Rule30.Recurrent (frame)
open Rule30.HiddenTile.Fir (view)
open Rule30.Routing.Op (LeftEq)
set_option Elab.async false

open Rule30.Packet (Has evolve)
open Routing.Op (readied)
open Ivy.Bud (Stored)

structure Contact (x y : Row) (m : Slot) : Prop where
  word : Has x (-19) (widthAt m) (shell m)
  base : ∀j : Int,j<0 → run x 7 (j-12)=batch second y j

def pin (x : Row) (b : Bool) : Row := fun j => if j= -8 then b else x j

variable {x y : Row} {m : Slot}

theorem contact (g : Held x (supply y) (packet m)) : Contact (run x 19) y m := by
  have r : Stored (frame x 1) (batch [316331] (batch second y)) (n m) (a m) :=
    Holly.route guards.1 g (firstRoute m)
  obtain ⟨f,h⟩ := readied (shielded guards.2.1) r.base
  have z : Has (frame x 1) (-19) 19 316331 := f
  have t := Stride.sound (z.append r.word) (present m).2.2.2
  rw [show Stride.elapsed (Stride.parse "33")=6 by decide] at t
  have e (k : Nat) (j : Int) : run (frame x 1) k j=run x (13+k) (j-6) := by
    have u : frame x 1=view (run x 13) (-6) := by
      funext i;rw [frame,view];congr 1 <;> omega
    rw [u,Fir.view_run,view,←run_add]
    congr 1;omega
  constructor
  · intro i l
    rw [t i l,e]
    congr 1;omega
  intro j l
  have w := h j l
  change run (frame x 1) 13 (j+13-19)=batch second y j at w
  rw [←run_add,←w,e]
  congr 1;omega

theorem Contact.native (g : Contact x y m) : x (-8)=false :=
  (g.word 11 (by have := (present m).1;omega)).symm.trans (present m).2.2.1

theorem Contact.quiet (g : Contact x y m) : pin x false=x := by
  funext j
  rw [pin]
  split
  · rename_i h
    rw [h,g.native]
  rfl

theorem Contact.alter (g : Contact x y m) (b : Bool) :
    Has (pin x b) (-19) (widthAt m) (changed m b) := by
  intro k l
  have r := (present m).2.1
  have e := altered m b ⟨k,by omega⟩
  dsimp only at e
  rw [e,pin,g.word _ l]
  split <;> split <;> first | rfl | omega

theorem Contact.pair (g : Contact x y m) (b : Bool) (t k : Nat)
    (l : t<7) (u : k<2) :
    run (pin x b) t (-19+t+k)=run x t (-19+t+k) := by
  have := (present m).1
  rw [←(g.alter b).after (m:=2) t (by omega) k u,←g.word.after (m:=2) t (by omega) k u]
  exact pairs m b ⟨t,l⟩ ⟨k,u⟩

theorem Contact.west (g : Contact x y m) (b : Bool) (t : Nat) (h : t≤7) :
    ∀j : Int,j< -19+↑t → run (pin x b) t j=run x t j := by
  induction t with
  | zero =>
    intro j hj
    rw [run,run,pin,if_neg (by omega)]
  | succ t ih =>
    intro j hj
    have e (w : Int) (l : w< -17+↑t) : run (pin x b) t w=run x t w := by
      by_cases u : w< -19+↑t
      · exact ih (by omega) w u
      rw [show w= -19+↑t+↑(w+19-↑t).toNat by omega]
      exact g.pair b _ _ (by omega) (by omega)
    rw [run,run,Rule30.step,Rule30.step,e _ (by omega),e _ (by omega),e _ (by omega)]

theorem Contact.restore (g : Contact x y m) (b : Bool) :
    Stored (view (run (pin x b) 7) (-12)) (batch second y)
      (outWidth m b) (evolve (changed m b) 7) := by
  constructor
  · intro j l
    rw [view,show -12+j=j-12 by omega,g.west b _ (by decide) _ (by omega)]
    exact g.base _ l
  have a := Stride.sound (g.alter b) (cross m b).2
  rw [(cross m b).1] at a
  intro j l
  rw [a _ l,view]
  congr 1;omega

theorem Contact.launch (g : Contact x y m) (b : Bool) :
    Held (view (run (pin x b) 72) (-42)) y (image m b) := by
  have a := Holly.route guards.2.2 (g.restore b) (finishRoute m b)
  have e : frame (view (run (pin x b) 7) (-12)) second.length=
      view (run (pin x b) 72) (-42) := by
    funext j
    rw [frame,Fir.view_run,←run_add,view,view,show second.length=5 by decide]
    congr 1 <;> omega
  rwa [e] at a

end Rule30.ForwardLoom.B75.Strike
