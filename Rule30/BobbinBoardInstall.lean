import Rule30.BobbinBoardReceipt
import Rule30.BobbinBoardInside

/-! The index, common tape bound and receiver offset depend only
on input length. Both the full X write and the skipped write use
the same geometric schedule. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Lace.Return
open HiddenTile.Ivy.Fifo (Word line)
open QueueVeto.Compare (Board)
open Rotor.Front.Pair.Compass
set_option maxRecDepth 12000
set_option Elab.async false

def offset (n : Nat) := 2^(40*n+13)
def board (u : Pairs) : Board where
  ps := u
  index := index u.length
  width := width u.length
  k := offset u.length
  room := by unfold index;omega

variable (u : Pairs)

theorem matchesAt : (board u).Matches (input u) := by
  refine ⟨?_,head u,fits u⟩
  intro i l g
  change i<index u.length+1 at l
  have a := Bobbin.blank (input u) i (index u.length-i) g
  rw [Nat.add_sub_of_le (by omega)] at a
  obtain ⟨v,e⟩ := head u
  rw [e] at a
  contradiction

theorem scale : 2^width u.length=4*offset u.length := by
  rw [width,offset,show 40*u.length+15=2+(40*u.length+13) by omega,Nat.pow_add]

theorem inside (h : same u) :
    (board u).trigger+72<Board.commandAt (input u) (index u.length+1) := by
  apply BoardBound.inside (matchesAt u) (postWidth u h)
  change offset u.length≤14*2^width u.length
  rw [scale]
  omega

theorem correctDay (h : same u) :
    BoardBound.payoff (board u) (input u)=endAt u.length := by
  change index u.length+1+(line source (input u) (index u.length+1)).length+
    (read (input u) (index u.length+1)).ones.length=_
  rw [postWidth u h,residue u h,show ([3,3] : Tape).length=2 from rfl,endAt,index,width]
  omega

theorem calm (h : same u) :
    BoardTail.onlyThree (BoardBound.tail (board u) (input u)) := by
  change BoardTail.onlyThree (read (input u) (index u.length+1)).ones
  rw [residue u h]
  simp [BoardTail.onlyThree]

theorem exactEnd (i : Nat) :
    line source (input u) i=[] ↔ same u ∧ endAt u.length≤i := by
  by_cases h : same u
  · rw [BoardBound.exactPayoff (matchesAt u) (calm u h),correctDay u h]
    simp [h]
  exact iff_of_false (fun e => h ((empty u).mp ⟨_,e⟩)) (fun a => h a.1)

theorem window : BoardBound.horizonAt (board u)=endAt u.length := by
  have l : index u.length+width u.length+7≤BoardBound.horizonAt (board u) := by
    change _≤BoardBound.horizon (index u.length) (width u.length) (offset u.length)
    rw [BoardBound.feasible,BoardBound.price,
      show index u.length+width u.length+7-index u.length=width u.length+7 by omega,
      Nat.pow_add,show (2^7:Nat)=128 from rfl,scale]
    omega
  have z := BoardBound.shortOffset (index u.length) (width u.length) (offset u.length)
    (by unfold width;omega) (by rw [scale];omega)
  change BoardBound.horizonAt (board u)=index u.length+width u.length+6 ∨
    BoardBound.horizonAt (board u)=index u.length+width u.length+7 at z
  unfold index width endAt at *
  omega

theorem certificate : (board u).Witness (input u) := by
  apply BoardBound.criterion.mpr
  refine ⟨matchesAt u,fun e => (Mark.agrees u).mpr ((empty u).mp e),fun h => ?_⟩
  rw [window]
  exact (exactEnd u _).mpr ⟨(Mark.agrees u).mp h,Nat.le_refl _⟩

end Rule30.ForwardLoom.Bobbin.Fifo.Lace.Return
