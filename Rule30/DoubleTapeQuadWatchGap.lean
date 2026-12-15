import Rule30.DoubleTapeQuadWatch

/-!
Every table entrance fixes 3330 cells below the mode. Even a
hypothetical second entrance with unrelated continuation would
force another stock prefix at the same offset.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Quad.Watch
open Ruler Routing.Op Two.Feedback
set_option Elab.async false

abbrev Map := State → State

def blank : Row := fun _ => false
def Mark (x : Row) (f : Map) := Pins (shift x (-2)) 3330 ((table f).make blank)
def Site (x : Row) (f : Map) (q : State) := Mark x f ∧ Mode x q

variable {x y : Row} {q r : State} {f g : Map} {t : Nat}

theorem site (h : Down x ((table f).make y)) (v : Mode x q) : Site x f q := by
  refine ⟨?_,v⟩
  intro i lo hi
  exact (h i hi).trans ((table f).preserve (n:=0) (x:=y) (y:=blank)
    (fun _ _ _ => by omega) i lo hi)

theorem Site.copy (a : Site x f q) (h : ∀ j≥(-3332:Int), y j=x j) : Site y f q := by
  refine ⟨?_,a.2.copy (fun _ _ => h _ (by omega))⟩
  intro i lo hi
  exact (h _ (by omega)).trans (a.1 i lo hi)

theorem Site.complete (a : Site x f q) :
    ∃ z, Down z ((table f).make blank) ∧ Mode z q ∧
      ∀ j≥(-3332:Int), x j=z j := by
  let z := fun j : Int => if j< -2 then (table f).make blank (j+2) else x j
  refine ⟨z,?_,a.2.copy (fun _ e => if_neg (by omega)),?_⟩
  · intro i hi
    rw [shift,show z (i+ -2)=(table f).make blank (i+ -2+2) from if_pos (by omega),
      show i+ -2+2=i by omega]
  intro i lo
  unfold z
  split
  · have e := a.1 (i+2) (by omega) (by omega)
    rwa [shift,show i+2+ -2=i by omega] at e
  rfl

theorem Site.output (a : Site x f q) : Mode (run x 3330) (f q) := by
  obtain ⟨z,d,v,h⟩ := a.complete
  apply (transfer d v).2.copy
  intro j lo
  have e := Ruler.same h 3330 (j-3330) (by omega)
  rwa [frame,frame,show j-3330+↑(3330:Nat)=j by omega] at e

theorem Site.unique (a : Site x f q) (b : Site x g r) : q=r ∧ f q=g r :=
  ⟨a.2.readout.symm.trans b.2.readout,a.output.readout.symm.trans b.output.readout⟩

theorem aperture (d : Down x ((table f).make y)) (v : Mode x q) :
    Impact 195 (Five.Guarded.after x 572 767) y (f q) := by
  have a := (table f).route.run (Loop.released (p:=table f) d v)
  change Five.Held (Recurrent.frame (port x 15) (table f).route.cost)
    (supply 195 y) ((table f).route.action (label q)) at a
  rw [Loop.route,Five.Device.cost_map,Five.Device.apply_map] at a
  change Five.Held (Recurrent.frame (port x 15) 10) (supply 195 y)
    (encode ((table f).next q)) at a
  rw [table_next,at195,Three.Cards.recurrent_after,Five.Guarded.after_after] at a
  have h := opening (q:=f q) a
  rw [Five.Guarded.after_after] at h
  exact h

theorem Site.burst (a : Site x f q) :
    ∃ w, Burst w (f q) ∧ ∀ j≥(-2565:Int), run x 572 (j-195)=w j := by
  obtain ⟨z,d,v,h⟩ := a.complete
  refine ⟨_,Watch.burst (aperture d v),?_⟩
  intro j lo
  rw [shield,if_neg (by unfold cells;omega),Five.Guarded.after,shift,
    ← Ruler.same h _ _ (by omega),frame]
  congr 1
  omega

theorem Site.gap (a : Site x f q) (b : Site (run x t) g r) (l : t≤1745) : t=0 := by
  obtain ⟨u,h,c⟩ := a.burst
  obtain ⟨v,i,d⟩ := b.burst
  apply h.gap i
  intro j lo
  rw [←d _ (by omega),←run_add,Nat.add_comm,run_add]
  have e : ∀ k≥(-2565:Int), u k=shift (run x 572) (-195) k :=
    fun k hk => (c k hk).symm
  have w := Ruler.same e t (j-t) (by omega)
  rwa [move,shift,frame,frame,Int.sub_add_cancel,show j-↑t+ -195+↑t=j-195 by omega] at w

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Quad.Watch
