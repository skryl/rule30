import Rule30.LampStopQuintWireRun

/-!
Each job adds a bounded finite strip to any existing checkerboard
exterior. Its placement and width are independent of all register
values, operands and Boolean tables.
-/
namespace Rule30.LampStop.Quint.Wire
open HiddenTile.Restart (Past)
open Borrow.Toggle (Word)
set_option Elab.async false
set_option maxHeartbeats 2200000

variable {x y : Row} {j k : Int}

private theorem under (h : Past y k) (l : k≤j-3) (w : Word) :
    Past (plant j w y) (k-40) := by
  intro i e
  rw [plant,if_pos (by omega)]
  exact h.underneath (j:=j-3) l _ _ i e

private theorem far (h : Past y k) (m : Nat) (l : k≤j-4*↑m-13)
    (d : Bool) (s : State) : Past (stage j d s y m) (k-40*↑m) := by
  induction m generalizing j with
  | zero =>
    intro i g
    rw [stage,face,if_pos (by omega)]
    exact h i (by omega)
  | succ m ih =>
    rw [stage,show k-40*↑(m+1:Nat)=k-40*↑m-40 by omega]
    exact under (ih (j:=j-4) (by omega)) (by omega) _

theorem installed (h : Past y k) (l : k≤j-208-13) (a : Job) :
    Past (install j a y) (k-2088) := by
  have v : Past (latch (j-40) a.table y) (k-1680) := by
    have e := Merge.west h (j-40) (Merge.code (gate a.table)) (by rw [Merge.length];omega)
    rw [Merge.length,show k-120*↑(14:Nat)=k-1680 by omega] at e
    exact e
  have f := far (j:=j-16) v 6 (by omega) false 0
  have z : Past (port (j-16) false (false ^^ a.operand)
      (tailstock (j-16) (latch (j-40) a.table y))) (k-1920) := by
    intro i e
    rw [port,if_pos (by omega)]
    exact f i (by omega)
  rw [install,enter,shell,show k-2088=k-1920-4*↑(12:Nat)-40-40-40 by omega]
  apply under _ (by omega)
  apply under _ (by omega)
  apply under _ (by omega)
  intro i e
  rw [plate,if_pos (by omega)]
  exact z.underneath (j:=j-12-3) (by omega) _ _ i e

theorem west (h : Past y k) (j : Int) (v : List Job) (l : k≤j-208*↑v.length-13) :
    Past (deck y j v) (k-2088*↑v.length) := by
  induction v generalizing j with
  | nil => simpa [deck] using h
  | cons a v ih =>
    rw [List.length_cons] at l
    rw [deck,List.length_cons,show k-2088*↑(v.length+1:Nat)=k-2088*↑v.length-2088 by omega]
    exact installed (ih (j-208) (by omega)) (by omega) a

theorem exterior (j : Int) (v : List Job) (b : Bool) :
    Past (board j v b) (j-13-2296*↑v.length) ∧
    (∀i,j<i → board j v b i=false) ∧
    ∀r i,i<j-13 → board j v b i=board j v r i := by
  refine ⟨?_,?_,?_⟩
  · intro i l
    rw [board,field,face,if_pos (by omega)]
    exact west (y:=fun i => decide (i%2=0)) (k:=j-13-208*↑v.length)
      (fun _ _ => rfl) j v (by omega) i (by omega)
  · intro i l
    rw [board,field,face,if_neg (by omega),if_neg (by omega)]
  intro r i l
  rw [board,field,field,face,face,if_pos l,if_pos l]

end Rule30.LampStop.Quint.Wire
