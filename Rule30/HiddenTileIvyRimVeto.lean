import Rule30.HiddenTileIvyRimWrap

/-! A writer or generated child veto also reaches the stationary
gate. On a reserve copy the resulting tapes agree forever with
the later one-cell change next to the sensor. The current clock
sample distinguishes the two times of intervention. -/
namespace Rule30.HiddenTile.Ivy.Rim
open Willow (Slot older newer)
open Twig (Feed state input Strike)
open Fir (view)

def veto (x : Row) (k d j : Nat) :=
  Alder.change x (period*k+(15977+d)) (933+↑j)

variable {x : Row} {k d j n : Nat} {i : Slot} {f : Feed}

theorem veto.view (x : Row) (k d j t : Nat) :
    block (veto x k d j t)=edit (block x) k d j t := by
  rw [block,veto,Willow.view_change,edit,block,
    show (933:Int)+↑j-16846= -15913+↑j by omega]

theorem Ready.suppressed (g : Ready x f i) (a : older (state f 0 i k)=true)
    (v : Strike d j) : veto x k d j (mark k) 0=true := by
  have h := Literal.Starts.modified g ((Literal.Starts.occupied g k).mpr a) v
  have q := sense h.fly.launch.free
  rw [releaseAt,Fir.view_run,←run_add,departure,Fir.view_run,←h.later _ (by decide),
    ←edit.turn,←veto.view,block,view,view,view] at q
  rw [Willow.pair.left] at q
  exact q

theorem Ready.affected (g : Ready x f i) (a : older (state f 0 i k)=true)
    (v : Strike d j) (u : Nat) :
    cells (veto x k d j) (k+1+u)=state f (k+1) (Twig.reset f 0 i k) u := by
  have h := Literal.Starts.restart g ((Literal.Starts.occupied g k).mpr a) v
  have e := h.stored u
  have z : block (veto x k d j (period*(k+1+u)))=
      run (restart (block x) k d j) (194945*u) := by
    rw [veto.view,Nat.mul_add,edit.after _ _ _ _ _ v];rfl
  rw [←z,block,view,view] at e
  rw [cells,if_neg (by omega),show veto x k d j (period*(k+1+u)) 16850=_ from e.1,
    show veto x k d j (period*(k+1+u)) 16853=_ from e.2,Twig.pair.restore]

namespace Reserve
open Fifo.Reserve (program copy longUnary)
open Fifo (feed)

theorem agreement (g : Loaded x (program n) [true,true]) (a : k%(n+2)<n)
    (v : Strike d j) : veto x k d j (mark k) 0=true ∧ drop x k (mark k) 0=false ∧
    ∀u,queue (veto x k d j) (k+1+u)=queue (drop x k) (k+1+u) := by
  have s := phase (Nat.le_of_lt a)
  have b : older (state (feed (program n)) 0 (input [true,true]) k)=true := by rw [s];rfl
  refine ⟨Ready.suppressed g b v,?_,?_⟩
  · rw [Ready.covered g s (by unfold mark period;omega),Ready.branch g,b];rfl
  intro u
  have e : feed (program n) k 2=input [true] := by
    rw [feed,Fifo.Reserve.rule,if_pos a]
    rfl
  rw [queue,queue,Ready.affected g b v,Ready.cellsAfter g s,Fifo.discarded,
    Fifo.stateAt (longUnary n).fits,(longUnary n).fits k,copy a,e]
  rfl

end Reserve
end Rule30.HiddenTile.Ivy.Rim
