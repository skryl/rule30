import Rule30.HiddenTileIvyGuarded

/-! A physical change at the occupied writer or its generated
child omits the current appendant. The pending queue suffix
survives. The true tape at the next turn is the old tail. -/
namespace Rule30.HiddenTile.Ivy.Fifo
open Willow (Slot older newer)
open Twig (input state reset Strike)
open CTS (Program)

variable {x : Row} {p : Program} {w : Word} {k d j : Nat}

theorem skipped (a : Word) (i : Slot) :
    takeOne a (tape (Willow.pair false (newer i)))=(tape i).tail := by
  have h : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by decide +revert
  rcases h with rfl|rfl|rfl|rfl <;> rfl

theorem discarded (p : Program) (i : Slot) (k : Nat) :
    reset (feed p) 0 i k=input (tape (state (feed p) 0 i k)).tail := by
  rw [reset,Nat.zero_add]
  change input (takeOne _ _) = _
  rw [skipped]

theorem restarted (x : Row) (k d j : Nat) :
    restart (machine x) k d j=machine (veto x k d j (period*(k+1))) := by
  rw [restart,machine,veto,machine,Willow.view_change,
    show (943:Int)+↑j-16856= -15913+↑j by omega]
  rfl

theorem Loaded.omit (g : Loaded x p w) (h : Fits p w) (a : occupied x k) (v : Strike d j) :
    Aligned (machine (veto x k d j (period*(k+1)))) (feed p) (k+1)
      (input (line p w k).tail) := by
  have e := Aligned.restart g (k:=k) a v
  rwa [restarted,discarded,stateAt h,h k,Nat.zero_add] at e

theorem Loaded.discard (g : Loaded x p w) (h : Fits p w) (a : occupied x k) (v : Strike d j) :
    read (veto x k d j) (k+1)=(line p w k).tail := by
  have e := (g.omit h a v).stored 0
  change (machine _) 4=older (input (line p w k).tail) ∧
    (machine _) 7=newer (input (line p w k).tail) at e
  rw [machine,Fir.view,Fir.view] at e
  rw [read,packet,show veto x k d j (period*(k+1)) 16860=_ from e.1,
    show veto x k d j (period*(k+1)) 16863=_ from e.2,Twig.pair.restore]
  exact (h k).tail

end Rule30.HiddenTile.Ivy.Fifo
