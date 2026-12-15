import Rule30.HiddenTileIvyMerge

/-! The 232-cell raw inputs of the edited and short branches
agree at every turn after the skipped write. -/
namespace Rule30.HiddenTile.Ivy.Literal
open Twig (state Strike Raw Feed)
open Willow (Slot older)
open Fir (view)

def panel (r : Nat → Row) (k : Nat) := view (r (period*k+15977)) 1611

variable {x : Row} {f : Feed} {i : Slot} {k d j : Nat}

theorem panel.actual (x : Row) (k : Nat) : panel (run x) k=aperture x k := by
  funext u
  rw [panel,aperture,window,Twig.read.actual,orbit,←run_add,machine,
    Fir.view_run,view,view,view]
  congr 1;omega

theorem panel.edited (x : Row) (k u : Nat) (v : Strike d j) :
    panel (veto x k d j) (k+1+u)=window (restart (machine x) k d j) u := by
  have eq (t : Nat) : edit (machine x) k d j t=machine (veto x k d j t) := by
    rw [machine,veto,machine,Willow.view_change,
      show (943:Int)+↑j-16856= -15913+↑j by omega]
    rfl
  funext a
  rw [panel,window,Twig.read.actual,orbit,←run_add,
    ←edit.after _ _ _ _ _ v,eq,machine,Nat.mul_add,Nat.add_assoc,view,view,view]
  congr 1;omega

theorem Mounted.future (g : Mounted x f i) (a : occupied x k) (v : Strike d j) (u : Nat) :
    Raw (panel (veto x k d j) (k+1+u)) (older (updated f 0 i k (k+1+u))) := by
  rw [panel.edited _ _ _ v,updated.after,Nat.zero_add]
  exact (Starts.restart g (k:=k) a v).sample _

end Rule30.HiddenTile.Ivy.Literal

namespace Rule30.HiddenTile.Ivy.Count.Peak
open Literal (Mounted panel)
open Twig (Strike)

variable {x y : Row} {n k d j : Nat}

theorem mergedRaw (g : Mounted x (maps (program n)) 3)
    (b : Mounted y (maps (program n)) 2) (a : k<n) (v : Strike d j) (u m : Nat) (l : m<232) :
    Literal.panel (veto x k d j) (k+1+u) m=Literal.panel (run y) (k+1+u) m := by
  have e := (g.future (literalAlive g k) v u).1 m l
  rw [lost a,if_neg (by omega),if_neg (by omega)] at e
  rw [Literal.panel.actual]
  simpa only [Int.zero_add] using e.trans ((b.raw _).1 m l).symm

end Rule30.HiddenTile.Ivy.Count.Peak
