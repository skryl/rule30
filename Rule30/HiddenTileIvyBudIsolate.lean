import Rule30.HiddenTileIvyBudVeto

/-! The hidden cell alone determines the next raw value.
At any completed hold even replacing the entire row strictly
beyond the twelve-cell word leaves that dependence unchanged. -/
namespace Rule30.HiddenTile.Ivy.Bud
open Willow (Slot)
open Twig (Raw)
open Fir (view)
open Recurrent (frame)

variable {x y z : Row} {i : Slot} {b : Bool} {n k u : Nat}

theorem Dormant.replace (g : Dormant x z b)
    (h : ∀j,j<12 → j≠10 → x j=y j) : Dormant y z (y 10) := by
  by_cases q : y 10=b
  · rw [q]
    constructor
    · intro j l
      rw [←h j (by omega) (by omega)]
      exact g.base j l
    intro a l
    rw [g.word a l]
    by_cases c : (0:Int)+↑a=10
    · rw [c,q,g.hidden]
    exact h _ (by omega) c
  have t : y 10=(!b) := by cases d : y 10 <;> cases b <;> simp_all
  rw [t]
  constructor
  · intro j l
    rw [←h j (by omega) (by omega)]
    exact g.base j l
  intro a l
  rw [g.swap.word a l,Mast.flip]
  split
  · rename_i c
    rw [c,t,g.hidden]
  exact h _ (by omega) (by assumption)

def releaseDelay (n u : Nat) := 39*(n-u+1)
def carrier (z : Row) (n u : Nat) := view z (16856+position n (u+1))

theorem Dormant.released (l : u≤n) (h : Dormant (carrier z n u) (stages (n-u) (supply n)) b) :
    Ready (run z (releaseDelay n u)) n (recovered b) := by
  have e : frame (carrier z n u) (3*(n-u+1))=machine (run z (releaseDelay n u)) := by
    funext a
    rw [frame,carrier,Fir.view_run,view,machine,view,releaseDelay,
      show 13*(3*(n-u+1))=39*(n-u+1) by omega,
      show 16856+position n (u+1)+(a-6*↑(3*(n-u+1):Nat))=16856+a by
        unfold position;omega]
  have w := h.finish
  rw [e] at w
  exact Aligned.start w

theorem Ready.isolated (g : Ready x n i) (k : Nat) (l : u≤n) (z : Row)
    (h : ∀j,j<12 → j≠10 → record (run x) n k (u+1) j=carrier z n u j) :
    Ready (run z (releaseDelay n u)) n (recovered (z (16856+position n (u+1)+10))) :=
  Dormant.released l ((g.memory k l).replace h)

theorem Ready.decision (g : Ready x n i) (k : Nat) (l : u≤n) (z : Row)
    (h : ∀j,j<12 → j≠10 → record (run x) n k (u+1) j=carrier z n u j)
    (v : Nat) :
    Raw (view (run z (releaseDelay n u+(length n*v+15977))) 1611)
      (z (16856+position n (u+1)+10)) := by
  have e := (g.isolated k l z h).raw v
  rw [run_add]
  rw [state] at e
  split at e
  · rw [recovered,Willow.pair.left] at e
    exact e
  rw [next,product.recovered,recovered,Willow.pair.left] at e
  exact e

end Rule30.HiddenTile.Ivy.Bud
