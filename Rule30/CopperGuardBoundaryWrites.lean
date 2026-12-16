import Rule30.CopperGuardBoundaryFollowing

/-!
There are arbitrarily many genuine high writes before and after
the selected one, within the same generation and before the first
alarm. Each writes exactly one fresh eight-cell record.
-/
namespace Rule30.Copper.GuardBoundary
open Rotor.Front.Pair.Compass
open Pulse (Word)
open Queue.Fast (Clock raw)
open Queue.Binary (age body)
open Queue.Flare (Base gate terminal Socket same inspect)
open Queue.Flare.Mill (slide slideRun)
open CTS (Program)
open Ruler (frame)
set_option maxRecDepth 8192
set_option Elab.async false
open Queue.Flare.Focus.Path (state live)
open Queue.Binary (elapsed Loaded Move parse)
open Queue.Flare.Focus (train)
open DoubleRelay.Bobbin
open GuardChime
open GuardPrompt (data records)
open GuardPier (Ready Flight)

open Track.Fixed (source)
open Track.Shape (table)

theorem production (P : Word) {s : CTS.Config (table P)} {b : Bool}
    (e : s.phase.val=2+b.toNat) : (table P).rules s.phase=Weave.letter b := by
  cases b
  · have g : s.phase=(⟨2,by change 2<8;decide⟩ : Code.Position (table P)) := Fin.ext e
    rw [g]
    rfl
  have g : s.phase=(⟨3,by change 3<8;decide⟩ : Code.Position (table P)) := Fin.ext e
  rw [g]
  rfl

theorem written (P w : Word) {j : Nat} {b : Bool}
    (f : Track.Fires (CTS.initial (table P) w) (2+b.toNat) j) :
    ∃v, (state (table P) w j).tape=true::v ∧
      (state (table P) w (j+1)).tape=v++Weave.letter b := by
  obtain ⟨a,e⟩ := f
  let s := state (table P) w j
  change s.tape.head?=some true at e
  cases g : s.tape with
  | nil => rw [g] at e;exact nomatch e
  | cons c v =>
    rw [g,List.head?_cons,Option.some.injEq] at e
    subst c
    refine ⟨v,rfl,?_⟩
    rw [Queue.Flare.Focus.Path.successor]
    change (CTS.next s).tape=_
    rw [CTS.next,g]
    exact congrArg (fun u => v++u) (production P (s:=s) (b:=b) a)

variable (x y : Nat)

theorem chosen (h : y<x) :
    ∃v, (queue x y (command x y)).tape=true::v ∧
      (queue x y (command x y+1)).tape=v++Weave.letter false :=
  written Track.Fixed.P (tape x y) (b:=false) (hit x y h).2.2

theorem twice (h : y<x) : 2*slot y<(data x y).length := by
  have e := jumps h y
  have g : 2≤cells y y := Nat.le_trans (by decide : 2≤2^1)
    (Nat.pow_le_pow_right (by decide) (by omega))
  rw [slot,length]
  unfold unit
  omega

def Write (j : Nat) := active x y (j+1) ∧
  ∃b v,(queue x y j).phase.val=2+b.toNat ∧ (queue x y j).tape=true::v ∧
    (queue x y (j+1)).tape=v++Weave.letter b

theorem record (i : Nat) (l : 2*i<(data x y).length) :
    ∃j, (tape x y).length+24*i+2≤j ∧ j≤(tape x y).length+24*i+3 ∧
      j<turn x y ∧ Write x y j := by
  let b := (data x y)[2*i]
  let j := 8*(data x y).length+(12*(2*i)+2+b.toNat)
  have f : Track.Fires (CTS.initial source (tape x y)) (2+b.toNat) j := by
    have g := Track.Shape.second_fires Track.Fixed.P (List.getElem?_eq_getElem l)
    rw [show 2*i%2=0 by omega] at g
    rw [show tape x y=Weave.input (data x y) from rfl]
    exact g
  have a : b.toNat≤1 := by cases b <;> decide
  have k : j<turn x y := by unfold j turn;omega
  obtain ⟨v,d,e⟩ := written Track.Fixed.P (tape x y) (b:=b) f
  rw [records]
  exact ⟨j,by unfold j;omega,by unfold j;omega,k,
    fun m u => presentNext _ _ m (by omega),b,v,f.1,d,e⟩

theorem both (h : y<x) (i : Nat) (l : 2*i+2≤slot y) :
    (∃j,(tape x y).length+24*i+2≤j ∧ j≤(tape x y).length+24*i+3 ∧
      j<command x y ∧ Write x y j) ∧
    (∃j,command x y+24*(i+1)≤j ∧ j≤command x y+24*(i+1)+1 ∧
      j<turn x y ∧ Write x y j) := by
  have a := twice x y h
  have b := even y
  obtain ⟨j,u,v,_,m⟩ := record x y i (by omega)
  obtain ⟨k,r,s,t,z⟩ := record x y (slot y/2+i+1) (by omega)
  unfold command
  exact ⟨⟨j,u,v,by omega,m⟩,⟨k,by omega,by omega,t,z⟩⟩

end Rule30.Copper.GuardBoundary
