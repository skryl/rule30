import Rule30.HiddenTileYewDemo

/-! Relate a selected archive write directly to one edit at
its physical site in the complete orbit. The later jobs are
allowed to run from the new arrival date. -/
namespace Rule30.HiddenTile.Yew
open Difference.Pivot.Port (Card)
open Fir (view)
open Oak (Strike)

def change (x : Row) (t : Nat) (j : Int) (d k : Nat) :=
  Alder.change x (t+(8642+d)) (j-8696+↑k)
def later (x : Row) (t : Nat) (j : Int) (d k : Nat) (cs : List Bool) :=
  view (change x t j d k (t+(ticks (loc cs) false+time cs)))
    (j+stepBy (loc cs) false+place cs)

variable {x : Row} {d k : Nat}

theorem cancel.viewAt (x : Row) (t : Nat) (j : Int) (d k : Nat) :
    cancel (view (run x t) j) d k=view (change x t j d k (t+12965)) (j-8695) := by
  rw [cancel,Elm.arrive,Fir.view_run,←run_add]
  have v : view (view (run x (t+8642)) j) (-8696)=view (run x (t+8642)) (j-8696) := by
    funext i;rw [view,view,view];congr 1;omega
  rw [v,Fir.view_history,←Alder.resume,change,show t+8642+d=t+(8642+d) by omega,
    show t+8642+4323=t+12965 by omega]
  funext i
  rw [view,view,view];congr 1;omega

theorem altered (x : Row) (t : Nat) (j : Int) (a : Strike d k) (cs : List Bool) :
    let z := view (run x t) j
    let y := dock (cancel z d k) (loc cs) false
    collect y cs=later x t j d k cs := by
  dsimp only
  let n := loc cs
  have e : dock (cancel (view (run x t) j) d k) n false=
      view (change x t j d k (t+ticks n false)) (j+stepBy n false) := by
    funext i
    rw [dock,view,Ruler.frame,cancel.viewAt,Fir.view_run,view,view,change,ticks,
      ←Nat.add_assoc t 12965,Pine.afterEdit _ (t+12965) (delay n false) (by have := a.early;omega)]
    rw [stepBy,ticks,stride.eq]
    congr 1;omega
  rw [e,orbit,later,Fir.view_run]
  unfold n change
  rw [←Nat.add_assoc t (ticks (loc cs) false),
    Pine.afterEdit _ (t+ticks (loc cs) false) (time cs) (by have := a.early;unfold ticks;omega)]
  funext i
  rw [view,view,view];congr 1;omega

theorem write (q : Card) (bs cs : List Bool) (a : Strike d k) :
    let w := bs++true::cs
    let v := later ((code q).row w) (before bs (true::cs)) (atSite bs (true::cs)) d k cs
    unpack q v (cs.length+1)=false::cs ∧
    Ready v q [] ∧ v (address q cs)≠origin q w (address q cs) := by
  have h := edited q bs cs a
  dsimp only [visit,stateAt] at h
  rw [altered _ _ _ a] at h
  exact h

end Rule30.HiddenTile.Yew
