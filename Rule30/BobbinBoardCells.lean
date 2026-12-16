import Rule30.BobbinLaceMarkBoard
import Rule30.BobbinBoardPad
import Rule30.BobbinBoardPair

/-! Keep the two independent operand fields of Lace Mark and
replace only the common terminal code. The new daughter survives
one extra sweep and changes the error stream's growth law. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Lace.Return
open HiddenTile.Ivy.Fifo (Word line)
open Mark (cell middle thirds fourths changed errors survivors)
set_option maxRecDepth 12000
set_option maxHeartbeats 1600000
set_option Elab.async false

def code (u : Pairs) := u.flatMap cell++suffix u.length
def input (u : Pairs) := Fifo.load (code u)
def target (u : Pairs) := u.flatMap Mark.middle++tail2 u.length
def generated (u : Pairs) := u.flatMap thirds++tail3

variable (u : Pairs)

theorem encoded : (code u).length=90*u.length+28 ∧ (code u).count true=50*u.length+10 := by
  rw [code,List.length_append,List.count_append,(Mark.sizes u).1,(Mark.sizes u).2,
    (size _).1,(size _).2]
  omega

theorem two : turns (scan 0 (input u)) 2=⟨4,target u⟩ := by
  rw [input,transduction,code,count.append,Mark.raw]
  simp only [prepare,pre,target]

theorem three : turns (scan 0 (input u)) 3=⟨4,generated u⟩ := by
  rw [turns,two]
  change send 4 (target u)=_
  rw [target,send.append,(Mark.block2 u).1]
  simp only [advance,pre,generated]

theorem four : turns (scan 0 (input u)) 4=⟨3,survivors u++[3]⟩ := by
  rw [turns,three]
  change send 4 (generated u)=_
  rw [generated,send.append,(Mark.block3 u).1]
  change pre (survivors u) (send 4 tail3)=_
  rw [mark]
  rfl

theorem settle : send 3 (survivors u++[3])=⟨4,bank (first 0) (5*errors u)⟩ := by
  induction u with
  | nil => rfl
  | cons x u ih =>
    rw [survivors,List.flatMap_cons,←survivors,List.append_assoc,send.append,fourths,errors]
    cases h : changed x
    · rw [Bool.toNat_false,Nat.zero_add]
      exact ih
    rw [Bool.toNat_true,show 5*(1+errors u)=5*errors u+5 by omega]
    change pre [0,4,0,4,0,4,0,4,0,4] (send 3 (survivors u++[3]))=_
    rw [ih]
    rfl

theorem five : turns (scan 0 (input u)) 5=⟨4,bank (first 0) (5*errors u)⟩ := by
  rw [turns,four]
  exact settle u

theorem growing (r : Nat) :
    (read (input u) (stamp (input u) (5+3*r))).ones.length=(2*r+2)*(5*errors u) := by
  rw [Fifo.exact,turns.add,five,stages]
  exact bankSize _ _

theorem persists {s : State} (z : s.ones=[]) (n : Nat) :
    (turns s n).ones=[] := by
  induction n with
  | zero => exact z
  | succ n ih =>
    rw [turns,turn,ih]
    rfl

theorem empty : (∃ i,line source (input u) i=[]) ↔ same u := by
  rw [halt,Depth.drop _ 5,five]
  constructor
  · rintro ⟨i,z⟩
    have h := persists z (3*i-i)
    rw [←turns.add,Nat.add_sub_of_le (by omega),stages] at h
    have l := bankSize i (5*errors u)
    change bank (first i) (5*errors u)=[] at h
    rw [h,List.length_nil] at l
    apply (Mark.bound u).2.mp
    by_cases g : errors u=0
    · exact g
    have := Nat.mul_pos (show 0<2*i+2 by omega) (show 0<5*errors u by omega)
    omega
  intro h
  rw [(Mark.bound u).2.mpr h]
  exact ⟨0,rfl⟩

end Rule30.ForwardLoom.Bobbin.Fifo.Lace.Return
