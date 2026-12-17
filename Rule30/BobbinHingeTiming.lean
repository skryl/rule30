import Rule30.BobbinHingeRig

/-! The accepting queue really empties before the physical controller opens. Both inputs launch their final matched command earlier. -/
namespace Rule30.ForwardLoom.Bobbin.Hinge
open HiddenTile.Ivy.Fifo (Word line)
open Fifo (Tape State phase scan turns stamp)
open Rotor.Front.Pair.Compass
open Copper.GuardDuet (Board)
set_option Elab.async false
set_option maxRecDepth 12000

open Queue.Binary (age body)

theorem ample (b : Board) (e : b.k=b.size) {i : Nat} (h : i≤b.index+b.width) :
    b.rate*age i []<b.opening := by
  have a := Nat.mul_le_mul_left b.rate (Nat.mul_le_mul_right 5
    (Nat.pow_le_pow_right (show 0<2 from by decide) h))
  rw [Nat.pow_add,←Nat.mul_assoc b.rate _ 5,←Nat.mul_assoc b.rate _ 5,←Nat.mul_assoc] at a
  change b.rate*2^i*5≤b.unit*b.size*5 at a
  have c := Nat.mul_le_mul_left b.unit (show 1+b.size*5≤
      1+2*b.flip.toNat+4*(b.size+1+b.k) by omega)
  rw [Nat.mul_add _ 1,Nat.mul_one,←Nat.mul_assoc] at c
  change b.unit+b.unit*b.size*5≤b.release at c
  have g := b.enough
  have f := b.opened
  change b.rate*(2^i*5)<b.opening
  rw [←Nat.mul_assoc]
  omega

variable (p : Test) (x : Word)

theorem times :
    let b := rig p x
    date p x 0<date p x (launch p x) ∧
    date p x (launch p x)<b.opening ∧ b.opening<b.visit ∧ b.visit<b.trigger := by
  have h := (matched p x).interval
  have g := h.2.1
  have v : 0<launch p x := by
    have e := p.room x.length
    unfold Weft.lead at e
    unfold launch
    omega
  rw [←h.1] at g
  exact ⟨(matched p x).ordered _ _ v (Nat.le_succ _),g,h.2.2⟩

theorem early : date p x 0<(rig p x).opening := Nat.lt_trans (times p x).1 (times p x).2.1

theorem exhaust (e : p.accept x=true) :
    ∃i,active p x i ∧ line source (p.input x) i=[] ∧
      launch p x<i ∧ i≤launch p x+p.space x.length ∧ date p x i<(rig p x).opening := by
  obtain ⟨i,a,b,c⟩ := last p x e
  refine ⟨i,a,b,?_,c,?_⟩
  · apply Nat.lt_of_not_ge
    intro h
    obtain ⟨v,d⟩ := nonempty p x
    have g := blankAt b h
    rw [d] at g
    contradiction
  rw [dateEq _ _ a,b]
  exact ample (rig p x) rfl c

theorem witness : (rig p x).Witness (p.input x) := by
  refine ⟨matched p x,?_,?_⟩
  · intro i h
    rw [(labels p x).1]
    exact p.correct x i h
  intro g
  rw [(labels p x).1] at g
  obtain ⟨i,a,b,_,_,d⟩ := exhaust p x g
  exact ⟨i,a,b,Nat.lt_trans d (Copper.GuardTrack.after _)⟩


end Rule30.ForwardLoom.Bobbin.Hinge
