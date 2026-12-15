import Rule30.HiddenTileIvyRimReturn

/-! The whole stationary clock trace during the intervention
turn remains identical to both unperturbed high packet traces. -/
namespace Rule30.HiddenTile.Ivy.Rim
open Ruler (frame)
open Rotor.Front.Pair.Compass (stock)
open Fir (view)
open Alder (change)

variable {x : Row} {t : Nat}

theorem reference (g : Corridor x 16999 3) (l : 68≤t) (a : rail 16999-2≤ -4-↑t) :
    run x t (-4)=stock (86+t) (-4-↑t) := stable (b:=true) g l a

theorem switchedAt (x : Row) : switched x=view (change x 68 (-3) 68) 68 := by
  have e : frame x 68=view (run x 68) 68 := by
    funext j
    rw [frame,view,Int.add_comm]
    rfl
  rw [switched,e,Willow.view_flip,change,if_neg (by decide)]
  rfl

theorem resumedAt (x : Row) (t : Nat) (j : Int) :
    frame (resumed x) t j=change x 68 (-3) (77+t) (j+↑(77+t:Nat)) := by
  rw [resumed,←Ruler.add,switchedAt,frame,Fir.view_run,←Pine.afterEdit _ _ _ (by decide),view]
  congr 1 <;> omega

theorem terminalAt (x : Row) : terminal x=view (change x 68 (-3) 170337) 16914 := by
  funext j
  rw [terminal,arrived,frameView,←Ruler.add,resumedAt,view,rail]
  congr 1 <;> omega

theorem steady (g : Corridor x 16999 3) (l : 77≤t) (a : rail 16999-2≤ -4-↑t) :
    change x 68 (-3) t (-4)=run x t (-4) := by
  rw [reference g (by omega) a]
  obtain ⟨_,w,h,e⟩ := g
  have z := Ash.corridor (lane h) (r:=t-77) (i:= -4-↑t) (by omega)
  rw [←Ruler.same (sameResume e) _ _ a,resumedAt,show 77+(t-77)=t by omega,
    Int.sub_add_cancel,show 163+(t-77)=86+t by omega] at z
  exact z

theorem under (g : Corridor x 16999 3) (l : 77≤t) (a : t≤date 16999)
    (j : Int) (d : j-↑t<rail 16999) : change x 68 (-3) t j=run x t j := by
  have r := preserved g (u:=t-77) (by unfold date at a;omega) _ d
  rwa [resumedAt,frame,show 77+(t-77)=t by omega,Int.sub_add_cancel] at r

theorem shadow (g : Corridor x 16999 3) (l : t≤170493) :
    change x 68 (-3) t (-4)=run x t (-4) := by
  by_cases r : t<68
  · rw [change,if_pos r]
  by_cases p : t<77
  · obtain ⟨u,e⟩ := Nat.exists_eq_add_of_le (show 68≤t by omega)
    have q := during (u:=u) g (by omega)
    rw [e,←q,switchedAt,frame,Fir.view_run,←Pine.afterEdit _ _ _ (by decide),view,
      show (68:Int)+(-72-↑u+↑u)= -4 by omega]
  by_cases z : rail 16999-2≤ -4-↑t
  · exact steady g (by omega) z
  by_cases a : t≤date 16999
  · exact under g (by omega) a _ (by omega)
  rw [show t=date 16999+(t-date 16999) by omega,Pine.afterEdit _ _ _ (by unfold date;omega),run_add]
  apply light_cone
  intro i _ v
  exact under g (by unfold date;omega) (Nat.le_refl _) i (by unfold rail date at *;omega)

end Rule30.HiddenTile.Ivy.Rim
