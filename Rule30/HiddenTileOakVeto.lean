import Rule30.HiddenTileOakCode
import Rule30.HiddenTileAshVeto

/-! A single edit at the writer or the later occupied head.
Either one suppresses the entire positive pulse and places
zero in the selector on the next visit. -/
namespace Rule30.HiddenTile.Oak
open Fir (view)
open Alder (change)
open Ash (period)
open Reed (history)

def Strike (d j : Nat) := d=0 ∧ j=738 ∨ d=98 ∧ j=831
def edit (x : Row) (k d j : Nat) := change x (period*k+(8642+d)) (-8696+↑j)
def exit (r : Nat → Row) (k : Nat) := view (r (period*k+12967)) (-8697)

variable {x : Row} {m : Menu} {k d j t : Nat}

theorem Strike.early (c : Strike d j) : d≤98 := by unfold Strike at c;omega

theorem Strike.stored (c : Strike d j) :
    Pine.Stored (history (Mast.row (Cedar.seed true)) d j) false := by
  rcases c with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact Cedar.edited Cedar.vetoes.1 (by decide)
  exact Cedar.edited Cedar.vetoes.2 (by decide)

theorem crossing (x : Row) (k d j : Nat) :
    exit (edit x k d j) k=view (Ash.edited (front (gate x k)) d j 12960) (-8690) := by
  funext i
  have align (z : Row) (u v : Nat) (a b : Int) :
      change (view z a) u b v=view (change z u (a+b) v) a := by
    rw [change,change]
    split
    · exact Fir.view_run _ _ _
    have p : Mast.flip (view (run z u) a) b=view (Mast.flip (run z u) (a+b)) a := by
      funext s
      simp [view,Mast.flip]
    rw [Fir.view_run,p,Fir.view_run]
  rw [exit,edit,Alder.resume,Ash.edited,front,align,view,view,view]
  rw [←Alder.resume _ 7 _ _ _,gate,show (7:Nat)+(8635+d)=8642+d by omega,
    show (-7:Int)+(-8689+↑j)= -8696+↑j by omega,show (-7:Int)+(-8690+i)= -8697+i by omega]

theorem Ready.reset (g : Ready m 0 x) (h : marked x k) (c : Strike d j) :
    East m k (exit (edit x k d j) k) false := by
  let u := front (gate x k)
  have a := Ash.ready (launch (g.live k).covered).1
  have e : (m k).use (gate x k 0)=true := (Cedar.transcript (g.live k).window 0).2.2.2.2.2.mp h
  rw [(launch (g.live k).covered).2,e] at a
  have z := a.edited (by have := c.early;omega : d≤4320) c.stored
  rw [Ash.editView] at z
  have w : Pine.Below (Ash.edited u d j 12958) (-8688)
      (Ash.mount (drive.make (ground m (k+1)))) := by
    intro i hi
    have a := z.2 (i+8689) (by omega)
    rw [view,view,show (-8689:Int)+(i+8689)=i by omega] at a
    exact a
  have v := Ash.guard w (s:=false) z.1
  dsimp only at v
  rw [Ash.edited,←Pine.afterEdit _ _ _ (by have := c.early;omega)] at v
  rw [crossing]
  exact v

end Rule30.HiddenTile.Oak
