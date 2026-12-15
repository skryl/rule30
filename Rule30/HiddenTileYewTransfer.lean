import Rule30.HiddenTileYewRecover

/-! A pulse passing a common receiver does not erase a discrepancy
stored farther west. The top changed address advances by a fixed
number of rays, even when the physical arrival time is changed. -/
namespace Rule30.HiddenTile.Yew
open Routing.Op (Pins)
open Difference.Pivot.Port (Card)
open Fir (view)
open Ruler (frame)

def stride (n : Nat) := 22998+423*n
def ticks (n : Nat) (b : Bool) := 12965+delay n b
def stepBy (n : Nat) (b : Bool) : Int := ↑(ticks n b)-↑(stride n)
def pass (x : Row) (n : Nat) (b : Bool) := dock (outlet x) n b

variable {x y p r : Row} {j : Int} {c : Card} {n w u : Nat} {b : Bool}

theorem stride.eq (n : Nat) : (stride n : Int)=21659-ray n := by
  unfold stride ray;omega

theorem move (x : Row) (n : Nat) (b : Bool) :
    pass x n b=view (run x (ticks n b)) (stepBy n b) := by
  funext i
  rw [pass,dock,view,frame,outlet,Fir.view_run,←run_add,view,view,ticks,stepBy,ticks,stride.eq]
  congr 1;omega

theorem rays (x : Row) (n : Nat) (b : Bool) :
    pass x n b=view (frame x (ticks n b)) (-↑(stride n)) := by
  rw [move]
  funext i
  rw [view,view,frame,stepBy];congr 1;omega

theorem Edge.dock (e : Edge x y j) (l : j<ray n)
    (a : Armed x b n w p) (d : Armed y b n u r) :
    Edge (Yew.dock x n b) (Yew.dock y n b) (j-(ray n+1)) := by
  have f : Rightmost (idle x (ray n)) (idle y (ray n)) j := by
    refine ⟨?_,?_⟩
    · rw [idle,idle,if_pos l,if_pos l]
      exact e.2.1
    intro i hi
    rw [idle,idle]
    split
    · exact e.2.2 _ hi (by unfold ray at *;omega)
    rfl
  have g := Ruler.front f (delay n b)
  refine ⟨by omega,?_,?_⟩
  · rw [Yew.dock,Yew.dock,view,view,show ray n+1+(j-(ray n+1))=j by omega,
      a.clasp.low (Nat.le_refl _) _ l,d.clasp.low (Nat.le_refl _) _ l]
    exact g.1
  intro i hi q
  by_cases h : i= -1
  · rw [h,a.arrive.2.1,d.arrive.2.1]
  rw [Yew.dock,Yew.dock,view,view,a.clasp.low (Nat.le_refl _) _ (by omega),
    d.clasp.low (Nat.le_refl _) _ (by omega)]
  exact g.2 _ (by omega)

theorem Edge.transfer (e : Edge x y j) (l : j+21660<ray n)
    (a : Armed (outlet x) b n w p) (d : Armed (outlet y) b n u r)
    (g : Pins y 21660 (panel c (fixed n r))) :
    Edge (pass x n b) (pass y n b) (j+↑(stride n)) := by
  rw [stride.eq,show j+(21659-ray n)=j+21660-(ray n+1) by omega]
  exact (e.release (by unfold ray at *;omega) g).dock l a d

end Rule30.HiddenTile.Yew
