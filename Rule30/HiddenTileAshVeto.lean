import Rule30.HiddenTileAshCourse

/-! A veto at either occupied contact suppresses all three
deviations. Every other sample through the turn is preserved
and the full low half-line is rearmed for the next turn. -/
namespace Rule30.HiddenTile.Ash
open Fir (view)
open Alder (change)
open Reed (history)

def edited (x : Row) (d j : Nat) := change x (8635+d) (-8689+↑j)

variable {x y : Row} {p : Bool} {t d j : Nat}

theorem editStep (x : Row) (d j t : Nat) (i : Int) (h : i< -8689) :
    edited x d j (t+1) i=step (edited x d j t) i := by
  by_cases l : 8635+d≤t
  · rw [edited,Pine.afterEdit _ _ _ l]
    rfl
  rw [edited,change,change,if_pos (show t<8635+d by omega)]
  split
  · rfl
  rw [show 8635+d=t+1 by omega,Nat.sub_self,run,Mast.flip,if_neg (by omega)]
  rfl

theorem editView (x : Row) (d j t : Nat) :
    history (arrive x) d j t=view (edited x d j (8635+t)) (-8689) := by
  rw [arrive,Fir.view_history,edited,Alder.resume]

theorem Ready.edited (g : Ready p x) (h : x 0=true) (l : d≤4320)
    (s : Pine.Stored (history (Mast.row (Cedar.seed true)) d j) false) :
    Course p (Ash.edited x d j) false := by
  have a := ready g.loaded
  rw [h] at a
  have z := a.edited l s
  rw [editView] at z
  have w : Pine.Below (Ash.edited x d j 12958) (-8688) (mount (back p)) := by
    intro i hi
    have eq := z.2 (i+8689) (by omega)
    rw [view,view,show (-8689:Int)+(i+8689)=i by omega] at eq
    exact eq
  have out := guard w (s:=false) z.1
  dsimp only at out
  rw [Ash.edited,←Pine.afterEdit _ _ _ (by omega)] at out
  refine ⟨?_,editStep x d j,?_,⟨out.1,out.2.2⟩,out.2.1,?_⟩
  · rw [Ash.edited,change,if_pos (by omega)]
    exact g
  · intro t h
    by_cases e : t<8635
    · rw [Ash.edited,change,if_pos (by omega)]
      exact g.early e
    have u := Birch.editCone (arrive x) (Mast.row (Cedar.seed true)) d j (t-8635) (-1)
      (by
        intro i lo hi
        rw [a _ (by omega),Cedar.source,if_neg (by omega)])
    rw [editView,show 8635+(t-8635)=t by omega,view] at u
    rw [edge,if_neg e]
    exact u.trans (s.1 (t-8635) 0)
  intro t
  exact Pine.afterEdit _ _ _ (by omega) _ x

def writer (x : Row) := edited x 0 738
def child (x : Row) := edited x 98 831

theorem Ready.writer (g : Ready p x) (h : x 0=true) : Course p (Ash.writer x) false :=
  g.edited h (by decide) (Cedar.edited Cedar.vetoes.1 (by decide))

theorem Ready.child (g : Ready p x) (h : x 0=true) : Course p (Ash.child x) false :=
  g.edited h (by decide) (Cedar.edited Cedar.vetoes.2 (by decide))

theorem contacts (g : Ready p x) (h : x 0=true) :
    Birch.At Spruce.reader (tape x) 0 0 [] 0 29 ∧
    Birch.At Spruce.reader (tape x) 49 3 [] 98 122 ∧
    run x 8635 (-7951)=true ∧ run x 8733 (-7858)=true := by
  have a := g.window
  rw [h] at a
  have z := a.lastBit
  rw [tape,arrive,Fir.view_run,Fir.view_run,←run_add] at z
  exact ⟨a.writerSite,a.childSite,a.firstBit,z⟩

end Rule30.HiddenTile.Ash
