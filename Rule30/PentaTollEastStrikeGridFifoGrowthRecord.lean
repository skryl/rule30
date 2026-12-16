import Rule30.PentaTollEastStrikeGridFifoGrowth

/-! On every generated command, a finite strip of the current row,
strictly east of the detector and packet, determines the complete
literal tape. The decoder needs the fixed source table and the
position of the right edge. No initial word or earlier row is supplied. -/
namespace Rule30.Penta.Toll.East.StrikeGrid.Fifo.Growth
open Uniform (job atSlot)
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 680

def index (w : List Bool) (r : Nat) :=
  if r≤w.length then r else w.length+1+(r-(job w).size)

def recover (a : Table) (x : Row) (r : Nat) :=
  let w := Inspect.original x r r
  config a (index w r) (tape a w (index w r))

def symbol (a : Table) (x : Row) (r i : Nat) :=
  let w := Inspect.original x r (r+i+1)
  (tape a w (index w r))[i]?

variable {a : Table} {w v : List Bool} {k i r j : Nat} {x : Row}

theorem rank (w : List Bool) (k : Nat) : index w (clock w k)=k := by
  have b := Uniform.bound w
  rw [index,clock]
  repeat' first | omega | split

theorem span (w : List Bool) (k : Nat) : k≤clock w k := by
  have b := Uniform.bound w
  rw [clock]
  split <;> omega

theorem sameDate (e : row w k=row v j) : w=v ∧ k=j := by
  obtain ⟨d,b⟩ := Inspect.unique (w:=w) (k:=clock w k) (v:=v) (j:=clock v j) e
  subst v
  exact ⟨rfl,(rank w k).symm.trans ((congrArg (index w) b).trans (rank w j))⟩

theorem readSymbol (a : Table) (w : List Bool) (k i : Nat) :
    symbol a (row w k) (clock w k) i=(tape a w k)[i]? := by
  rw [symbol,row,Inspect.found]
  by_cases l : w.length≤clock w k+i+1
  · rw [List.take_of_length_le l]
    rw [rank]
  have d := span w k
  have h : clock w k=k := by rw [clock,if_pos (by omega)]
  rw [h]
  have z : index (w.take (k+i+1)) k=k := by
    rw [index,if_pos (by rw [List.length_take];omega)]
  rw [z,tape,tape,List.getElem?_append_left (by simp;omega),
    List.getElem?_append_left (by simp;omega),List.getElem?_drop,List.getElem?_drop,
    List.getElem?_take_of_lt (by omega)]

theorem archived (a : Table) (l : w.length≤k) (h : Inspect.Strip x (row w k) (clock w k)) :
    recover a x (clock w k)=config a k (tape a w k) := by
  have b := (Inspect.retained (Nat.le_trans l (span w k)) h).1
  rw [recover,b]
  rw [rank]

theorem complete (a : Table) (l : w.length≤k) :
    recover a (row w k) (clock w k)=config a k (tape a w k) :=
  archived a l (fun _ _ _ => rfl)

theorem edge (w : List Bool) (k : Nat) (i : Int) (l : 8+↑(524288*clock w k:Nat)≤i) :
    row w k i=decide (i=8+↑(524288*clock w k:Nat)) :=
  Ledger.moves (Inspect.edge w) _ i l

theorem operation (a : Table) (l : w.length≤k) (g : tape a w k≠[]) :
    CTS.next (recover a (row w k) (clock w k))=recover a (row w (k+1)) (clock w (k+1)) := by
  rw [complete a l,complete a (show w.length≤k+1 by omega),advance g]

theorem unbounded (a : Table) (w : List Bool) (e : Cyclic.flag w w.length=true) (n : Nat) :
    ∃k,n<(recover a (row w k) (clock w k)).tape.length ∧
      read (row w k)=(recover a (row w k) (clock w k)).tape.headD false ∧
      ¬Plate.alarm.eventually (Uniform.encoding.row w) := by
  let k := w.length+7*n
  have l : w.length≤k := by unfold k;omega
  have g : tape a w k≠[] := by simp [empty,e]
  have t : 7*(n+1)≤(tape a w k).length := grows a w e n
  refine ⟨k,?_⟩
  rw [complete a l]
  refine ⟨Nat.lt_of_lt_of_le (by omega) t,head g,?_⟩
  rintro ⟨s,h⟩
  have b := ((firstReport a w s).mp h).1
  rw [empty] at b
  exact Bool.false_ne_true (b.2.symm.trans e)

theorem singleton (a : Table) (n : Nat) :
    ∃k,n<(recover a (row [true] k) (clock [true] k)).tape.length ∧
      read (row [true] k)=(recover a (row [true] k) (clock [true] k)).tape.headD false ∧
      ¬Plate.alarm.eventually (Uniform.encoding.row [true]) :=
  unbounded a [true] rfl n

end Rule30.Penta.Toll.East.StrikeGrid.Fifo.Growth
