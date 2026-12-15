import Rule30.HiddenTileBufferStage

/-! A final run of middle pieces brings the regenerated signal
to the same fixed detector as the two-gate register. -/
namespace Rule30.HiddenTile.Buffer
open Ruler (frame)
open Pace Pace.Piece
open Balance (blanks plain)
open Register (drive tape)

def spanTime (n : Nat) := 68*n
def center (n : Nat) : Int := 10*↑n-9
def endTime (n : Nat) := spanTime n+10
def boundary (n : Nat) : Int := -↑(endTime n)
def zeros := tape false false false
def terminal (n : Nat) : Row := fun i =>
  if i<boundary n then Restart.under drive 0 (endTime n) zeros i
  else lane false 0 (i-center n)

def Final (x : Row) (n : Nat) (e : Bool) :=
  Signal x (center n) e ∧ ∀ i, i<center n → x i=terminal n i

def Finish (x : Row) (n : Nat) (e : Bool) := ∃ y,
  Signal y (center n) e ∧ Cold y (center n) 0 (blanks n++[middle]) ∧
  ∀ i≥boundary n, x i=y i

variable {x y : Row} {n t : Nat} {j : Int} {e : Bool}

theorem flat (q : ∀ i<j, y i=lane false 0 (i-j)) (n : Nat) :
    Cold y j 0 (blanks n++[middle]) := by
  have l : ∀ i : Fin 78,
      lane false 0 (↑i.val-78)=(body middle 0).testBit i.val := by decide +kernel
  have p : Strip y (j-↑(span middle)) (span middle) (body middle 0) := by
    intro i hi
    change i<78 at hi
    rw [q _ (by change j-↑(78:Nat)+↑i<j;omega),
      show j-↑(span middle)+↑i-j=↑i-78 by change j-↑(78:Nat)+↑i-j=_;omega]
    exact l ⟨i,hi⟩
  induction n generalizing j with
  | zero => exact ⟨p,trivial⟩
  | succ n ih =>
    rw [blanks,List.replicate_succ,List.cons_append,Cold]
    refine ⟨p,?_⟩
    have h : ∀ i<j-↑(span middle), y i=lane false 0 (i-(j-↑(span middle))) := by
      intro i hi
      change i<j-↑(78:Nat) at hi
      rw [q _ (by omega),lane,lane,
        show (i-(j-↑(span middle)))%26=(i-j)%26 by change (i-(j-↑(78:Nat)))%26=_;omega]
    apply ih h
    intro i hi
    change i<78 at hi
    rw [h _ (by change j-↑(78:Nat)-↑(78:Nat)+↑i<j-↑(78:Nat);omega),
      show j-↑(span middle)-↑(span middle)+↑i-(j-↑(span middle))=↑i-78 by
        change j-↑(78:Nat)-↑(78:Nat)+↑i-(j-↑(78:Nat))=_;omega]
    exact l ⟨i,hi⟩

theorem Final.track (p : Final x n e) : Finish x n e := by
  let y : Row := fun i => if i<center n then lane false 0 (i-center n) else x i
  have f (t : Nat) (i : Int) (l : center n≤i) : frame y t i=frame x t i :=
    Ruler.same (a:=center n) (fun j h => if_neg (by omega)) t i l
  refine ⟨y,?_,flat (fun i h => if_pos h) n,?_⟩
  · constructor
    · intro t h i hi
      rw [f _ _ (by omega)]
      exact p.1.1 _ h i hi
    obtain ⟨i,l,q⟩ := p.1.2
    refine ⟨i,l,?_⟩
    intro u hu
    rw [f _ _ (by omega)]
    exact q u hu
  intro i hi
  dsimp only [y]
  split
  · rename_i h
    rw [p.2 _ h,terminal,if_neg (by omega)]
  rfl

theorem Final.low (p : Final x n e) :
    ∀ i, i< -(↑(endTime n):Int) → x i=Restart.under drive 0 (endTime n) zeros i := by
  intro i hi
  rw [p.2 _ (by unfold endTime spanTime at hi;unfold center;omega),
    terminal,boundary,if_pos hi]

end Rule30.HiddenTile.Buffer
