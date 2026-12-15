import Rule30.HiddenTileElmCross

/-! Exact first arrivals for every westward delivery distance. -/
namespace Rule30.HiddenTile.Elm
open Rotor.Front.Pair.Compass (Lane bit stock)
open Fir (view)
open Ruler (frame)

variable {x : Row} {k t : Nat}

private theorem prelude (g : Sent x true) (l : t<55) {i : Int} (h : i≤ -73) :
    run x t i=bit (81+i+10*↑t) := by
  have w : run x t i=run (stock 63) t i := by
    apply light_cone
    intro u _ b
    rw [g.1 _ (by omega),wall,if_pos (by omega)]
  have q := congrFun (Rotor.Front.Pair.Compass.DoubleTape.phase 63 t) (i-↑t)
  rw [frame,Int.sub_add_cancel] at q
  rw [w,q,stock]
  exact bit.same (by omega)

private theorem reached (g : Sent x true) (j : Nat) :
    Lane .left (view (run x (55+41*j)) (↑(55+41*j:Nat))) (118+41*j) (-86-47*↑j) := by
  have a := (g.left.left j).1
  rw [←Ruler.add,show frame x (55+41*j)=view (run x (55+41*j)) (↑(55+41*j:Nat)) by
    funext i
    rw [view,frame,Int.add_comm]] at a
  exact a

theorem Sent.first (g : Sent x true) (l : 12≤k) (h : t≤travel k-18) :
    (run x t (distance k)≠bit (81+distance k+10*↑t) ↔ t=travel k-18) ∧
    (t≤travel k-40 → (detector.fires (view (run x t) (distance k)) ↔ t=travel k-40)) := by
  unfold travel at *
  by_cases e : t<55
  · rw [prelude g e (by unfold distance;omega)]
    refine ⟨iff_of_false (by simp) (by omega),fun _ => iff_of_false ?_ (by omega)⟩
    apply silent (p:=81+distance k+10*↑t)
    intro i
    rw [view,prelude g e (by unfold distance;omega)]
    exact bit.same (by omega)
  obtain ⟨j,u,rfl,f⟩ : ∃j u,t=55+41*j+u ∧ u<41 :=
    ⟨(t-55)/41,(t-55)%41,by omega,by omega⟩
  let a : Int := -86-47*↑j
  let r : Int := distance k-↑(55+41*j:Nat)
  let y := view (run x (55+41*j)) (↑(55+41*j:Nat))
  have v : Lane .left y (118+41*j) a := reached g j
  have w : view (run x (55+41*j+u)) (distance k)=view (run y u) r := by
    funext i
    unfold y r
    rw [Fir.view_run,←run_add,view,view,view,show
      ↑(55+41*j:Nat)+(distance k-↑(55+41*j:Nat)+i)=distance k+i by omega]
  have z := congrFun w 0
  rw [view,view,Int.add_zero,Int.add_zero] at z
  rw [z,w,bit.same (i:=81+distance k+10*↑(55+41*j+u:Nat))
    (j:=95+(r-a)+10*↑u) (by unfold r a;omega)]
  by_cases q : j+1=k
  · have d : r=a := by unfold r a distance;omega
    rw [d,Int.sub_self,Int.add_zero,Slab.approaching v (by omega)]
    refine ⟨by omega,fun h => ?_⟩
    rw [Slab.enters v (by omega)]
    omega
  have d : r≤a-6 := by unfold r a distance;omega
  rw [Slab.quiet v f (Or.inl (by omega))]
  exact ⟨iff_of_false (by simp) (by omega),fun _ => iff_of_false (Slab.clear v f d) (by omega)⟩

end Rule30.HiddenTile.Elm
