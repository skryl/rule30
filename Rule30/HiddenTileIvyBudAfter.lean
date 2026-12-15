import Rule30.HiddenTileIvyBudIsolate

/-! On the longer eastward leg, site zero still sees exactly
the original data pulses. The receiver can be farther east by
an arbitrary multiple of 18 sites. -/
namespace Rule30.HiddenTile.Ivy.Bud
open Willow (Slot)
open Ruler (frame)
open Fir (view)

variable {x y z v : Row} {r s : Nat → Row} {i a : Slot} {n t : Nat}

theorem lower (g : Launched x (reach n) i y) (h : Launched v (reach n) a y)
    (l : t≤date (reach n)) : ∀j,j<rail (reach n)-2 → frame x t j=frame v t j := by
  induction t with
  | zero =>
    intro j e
    rw [Ruler.origin,Ruler.origin,g.2.1 _ (by unfold rail at e;omega),h.2.1 _ (by unfold rail at e;omega)]
  | succ t ih =>
    intro j e
    have eq (k : Int) (u : k<rail (reach n)) : frame x t k=frame v t k := by
      by_cases b : k<rail (reach n)-2
      · exact ih (by omega) k b
      rw [g.free.fence (by omega) (by omega) u,h.free.fence (by omega) (by omega) u]
    rw [Ruler.add,Ruler.add v,Rotor.tick,Rotor.tick,
      eq _ (by omega),eq _ (by omega),eq _ (by omega)]

theorem late (g : Launched x (reach n) i y) (h : Launched v (reach n) a y)
    (l : horizon<t) (u : t≤503+10*reach n) : run x t (-14)=run v t (-14) := by
  by_cases b : t≤178+9*reach n
  · have fixed (z : Row) (q : Slot) (p : Corridor z (reach n) q) :
        run z t (-14)=Rotor.Front.Pair.Compass.bit (17+10*↑t) := by
      obtain ⟨_,w,f,e⟩ := p
      have a := Ruler.same e t (-14-↑t) (by unfold rail;omega)
      rw [frame,frame,Int.sub_add_cancel] at a
      rw [a,f.passed (by unfold horizon at l;omega),ordinary _ _ (by unfold horizon at l;omega)]
    rw [fixed _ _ g.free,fixed _ _ h.free]
  by_cases d : t≤date (reach n)
  · have e := lower g h d (-14-↑t) (by unfold rail;omega)
    rwa [frame,frame,Int.sub_add_cancel] at e
  rw [show t=date (reach n)+(t-date (reach n)) by omega,run_add,run_add v]
  apply light_cone
  intro j _ z
  have e := lower g h (Nat.le_refl _) (j-↑(date (reach n))) (by unfold rail date at *;unfold reach at *;omega)
  rwa [frame,frame,Int.sub_add_cancel] at e

theorem response (g : Corridor x (reach n) i) (l : t≤horizon) :
    run x t (-14)=wave i t := by
  obtain ⟨_,y,h,e⟩ := g
  have a := Ruler.same e t (-14-↑t) (by unfold rail reach;unfold horizon at l;omega)
  rw [frame,frame,Int.sub_add_cancel] at a
  rw [a]
  rcases Nat.lt_or_ge t 179 with u|u
  · exact h.scan u
  exact h.passed u

end Rule30.HiddenTile.Ivy.Bud
