import Rule30.HiddenTileHollyNineSync

/-! At this site only the marked visit can be distinguished. The
remainder of the entire trace is identical on all inputs running
the same program, including the gaps between launch windows. -/
namespace Rule30.HiddenTile.Holly.Home.Nine

open Ruler (frame)
open Fir (view)
variable {x y v : Row} {i a : Phase} {n t : Nat} {o : Op} {f : Feed}

theorem Launched.lower (g : Launched x n i y) (h : Launched v n a y)
    (l : t≤date n) : ∀j,j<rail n-2 → frame x t j=frame v t j := by
  induction t with
  | zero =>
    intro j e
    rw [Ruler.origin,Ruler.origin,g.2.1 _ (by unfold rail at e;omega),h.2.1 _ (by unfold rail at e;omega)]
  | succ t ih =>
    intro j e
    have eq (k : Int) (u : k<rail n) : frame x t k=frame v t k := by
      by_cases b : k<rail n-2
      · exact ih (by omega) k b
      rw [g.free.fence (by omega) (by omega) u,h.free.fence (by omega) (by omega) u]
    rw [Ruler.add,Ruler.add v,Rotor.tick,Rotor.tick,
      eq _ (by omega),eq _ (by omega),eq _ (by omega)]

theorem Launched.same (g : Launched x 1031 i y) (h : Launched v 1031 a y)
    (l : t≤11400) {j : Int} (u : j≤ -85) (d : j= -85 → t≠486) :
    run x t j=run v t j := by
  by_cases b : rail 1031-2≤j-↑t
  · rw [g.free.hears b u,h.free.hears b u,if_neg (by omega),if_neg (by omega)]
  by_cases p : t≤date 1031
  · have e := g.lower h p (j-↑t) (by omega)
    rwa [frame,frame,Int.sub_add_cancel] at e
  rw [show t=date 1031+(t-date 1031) by omega,run_add,run_add v]
  apply light_cone
  intro w _ z
  have e := g.lower h (Nat.le_refl _) (w-↑(date 1031)) (by unfold rail date at *;omega)
  rwa [frame,frame,Int.sub_add_cancel] at e

theorem sameEarly (g : Held x (turn o y) i) (h : Held v (turn o y) a)
    (l : t≤952) : run x t sensor=run v t sensor := by
  have u := o.bound
  by_cases b : t<13*(cost o.pre+19)
  · apply light_cone
    intro j _ e
    unfold sensor at e
    rw [g.base _ (by omega),h.base _ (by omega)]
  let z := cold (arm 1031 (batch (landing o.alt) (load o.post y)))
  have q := (sent (y:=z) (flying g).2).base
  have r := (sent (y:=z) (flying h).2).base
  obtain ⟨w,e⟩ := Nat.exists_eq_add_of_le (show 13*(cost o.pre+19)≤t by omega)
  rw [e,resumed,resumed v,Recurrent.frame_add,Recurrent.frame_add v]
  apply light_cone
  intro j _ c
  unfold sensor at c
  rw [q _ (by omega),r _ (by omega)]

theorem sameRest (g : Held x (turn o y) i) (h : Held v (turn o y) a)
    (l : t≤12287) (d : t≠1438) : run x t sensor=run v t sensor := by
  by_cases b : t≤952
  · exact sameEarly g h b
  have q := o.bound
  let r := t-(13*cost o.pre+887)
  let j := (-115:Int)+6*↑(cost o.pre)
  have w := (flying g).launching.same (flying h).launching (j:=j) (t:=r)
    (by unfold r;omega) (by unfold j;omega) (by unfold j r;omega)
  rw [start,start,Fir.view_run,Fir.view_run,view,view,←run_add,←run_add] at w
  rw [show t=13*cost o.pre+(887+r) by unfold r;omega,resumed,resumed v,
    show sensor+6*↑(cost o.pre)= -754+j by unfold sensor j;omega]
  exact w

theorem Aligned.trace (g : Aligned x f 0 i) (h : Aligned v f 0 a) (t : Nat)
    (r : ∀k,t=period*k+1438 →
      (active (f k) (state f 0 i k) ↔ active (f k) (state f 0 a k))) :
    run x t sensor=run v t sensor := by
  let k := t/period
  let u := t%period
  have l : u<12287 := by unfold u period;omega
  have e : t=period*k+u := (Nat.div_add_mod _ _).symm
  by_cases p : u=1438
  · have z := r k (by omega)
    rw [show t=anchor k+486 by unfold anchor;omega,g.hears _ _ (by decide),
      h.hears _ _ (by decide),heard,heard]
    simp only [z]
  rw [e,run_add,run_add v]
  exact sameRest (g.after k).ready (h.after k).ready (by omega) p

end Rule30.HiddenTile.Holly.Home.Nine
