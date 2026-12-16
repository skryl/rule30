import Rule30.ForwardLoomBobbinMachine

namespace Rule30.ForwardLoom.Bobbin.Machine

open HiddenTile.Ivy.Fifo (Word line)
open Rotor.Front.Pair.Compass
open Queue (limit panel)
open Fifo.Depth (stops)

/-- Two different front bits after the same prefix. The rest of
each tape is unrestricted. -/
theorem edgeOfBit (u v w : Word) :
    Rightmost (Logic.seed (u++false::v)) (Logic.seed (u++true::w))
      ((panel source).tap (limit 0 u+1)) := by
  unfold Logic.seed
  rw [Queue.encoded,Queue.encoded]
  change Rightmost ((panel source).deck 0 _) ((panel source).deck 0 _) _
  constructor
  · intro h
    have a := Siren.firstBit (panel source) 0 u false v
    have b := Siren.firstBit (panel source) 0 u true w
    unfold Siren.changed at a b
    dsimp only at a b
    rw [h,b] at a
    contradiction
  · intro i l
    exact (Siren.preservedBand (panel source) 0 u (false::v) 1 _ (Queue.twice _).symm i l).trans
      (Siren.preservedBand (panel source) 0 u (true::w) 1 _ (Queue.twice _).symm i l).symm

def headWord (d : Nat) := copies P (pads d) ++ [false]
def cut (d : Nat) := (panel source).tap (limit 0 (headWord d)+1)
def branch (d : Nat) (b : Bool) := seed d (if b then .x else .w)
def ordinary (d : Nat) (b : Bool) := Logic.seed (branch d b)

theorem selected (d : Nat) :
    Rightmost (ordinary d false) (ordinary d true) (cut d) := by
  have e := edgeOfBit (headWord d) [false,false,true] [false,false,false]
  simpa only [ordinary,branch,cut,seed,tape,caps,headWord,X,W,copies,
    Nat.sub_zero,List.append_nil,List.append_assoc,List.cons_append,List.nil_append,
    Bool.false_eq_true,if_false,if_true] using e

theorem outcome (d : Nat) (b : Bool) : report (ordinary d b) ↔ b=false := by
  unfold ordinary Logic.seed
  rw [exactReader]
  cases b
  · exact iff_of_true ⟨_,(terminalTime d _).mpr (Nat.le_refl _)⟩ rfl
  exact iff_of_false (fun ⟨k,h⟩ => persistent (i:=.x) (Or.inl rfl) d k h) (by decide)

theorem distance (d : Nat) : cut d< -(75*(d:Int)+124) := by
  have h := Queue.Diagonal.horizon source (limit 0 (headWord d)+1)
  unfold cut
  have e : limit 0 (headWord d)+1=75*d+124 := by
    unfold limit headWord
    rw [List.length_append,copies.length]
    change 0+3*(5*pads d+1)+1=_
    unfold pads
    omega
  rw [e] at h ⊢
  omega

theorem shared (d t : Nat) :
    Rightmost (run (ordinary d false) t) (run (ordinary d true) t) (cut d+↑t) :=
  (selected d).after t

theorem deadline (i : Int) (n : Nat) :
    ∃ x y : Row, report x ∧ ¬report y ∧
      ∀ t≤n, ∀ j≥i, run x t j=run y t j := by
  let d := n+i.natAbs
  refine ⟨_,_,(outcome d false).mpr rfl,fun h => Bool.noConfusion ((outcome d true).mp h),?_⟩
  intro t l j u
  have a := distance d
  exact (shared d t).2 _ (by unfold d at *;omega)

end Rule30.ForwardLoom.Bobbin.Machine
