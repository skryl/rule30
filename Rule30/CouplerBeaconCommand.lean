import Rule30.CouplerBeaconPass
import Rule30.CouplerReturnRenew

/-! Locate the head inside the unmodified cyclic command stream.
The low and high cases both use a real phase-5 command. -/
namespace Rule30.Coupler.Beacon
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open Track
set_option maxHeartbeats 390000
set_option maxRecDepth 7000
set_option Elab.async false

variable {α : Type} (a : Alphabet α) (c : Controller α)
open Rotor.Front.Pair.Compass
open Queue.Flare.Focus.Path (state)
open Return (table prog begin atStep out standing)
open Weave (Machine clock)

def offset := 8*cell a+1

def Fires (P w : Word) (k : Nat) (b : Bool) :=
  Queue.Flare.Focus.Path.live (prog P) (Weave.input w) (k+1) ∧
  (state (prog P) (Weave.input w) k).phase.val=5 ∧
  ∃ t, atStep P w k=b::t ∧ atStep P w (k+1)=t++(if b then out P true else [])

private theorem decompose {v : Word} {i : Nat} {b : Bool} (x : v[i]?=some b) :
    ∃u y,v=u++b::y ∧ u.length=i := by
  induction i generalizing v with
  | zero =>
    cases v with
    | nil => contradiction
    | cons d v =>
      have e : d=b := Option.some.inj x
      exact ⟨[],v,by rw [e];rfl,rfl⟩
  | succ j ih =>
    cases v with
    | nil => simp at x
    | cons d v =>
      obtain ⟨u,y,e,l⟩ := ih x
      exact ⟨d::u,y,by rw [e];rfl,by simp [l]⟩

theorem exposed {P w v : Word} {k : Nat} {b : Bool}
    (e : iterateSource CTS.next (begin P w) k=Weave.start (table P) (true,v))
    (x : v[cell a]?=some b) : Fires P w (k+offset a) b := by
  obtain ⟨u,y,rfl,l⟩ := decompose x
  let tail := Weave.input y++Weave.middle (u.flatMap ((table P).write true))
  have f : iterateSource CTS.next (begin P w) (k+8*cell a)=
      ⟨Weave.slot true,Weave.letter b++tail⟩ := by
    rw [Code.plus,e,←l]
    have z := Code.passBy (p:=prog P) (Weave.slot true) (Weave.input u) (Weave.input (b::y))
    unfold prog at z
    rw [Weave.written,Weave.length,Weave.fixed] at z
    have r : Weave.input (u++b::y)=Weave.input u++Weave.input (b::y) := List.flatMap_append
    rw [Weave.start]
    dsimp only
    rw [r,z]
    simp only [tail,Weave.input,List.flatMap_cons,List.append_assoc]
  let z := List.replicate 6 false++tail++(if b then [] else out P false)
  have t : (state (prog P) (Weave.input w) (k+offset a)).phase.val=5 ∧
      atStep P w (k+offset a)=b::z ∧
      atStep P w (k+offset a+1)=z++(if b then out P true else []) := by
    change (iterateSource CTS.next (begin P w) _).phase.val=_ ∧
      (iterateSource CTS.next (begin P w) _).tape=_ ∧ (iterateSource CTS.next (begin P w) _).tape=_
    rw [offset,←Nat.add_assoc,Code.plus,f,Code.plus _ (k+8*cell a+1) 1,Code.plus,f]
    cases b <;> simp only [z,Bool.false_eq_true,if_true,if_false,List.append_nil] <;>
      exact ⟨rfl,rfl,rfl⟩
  exact ⟨standing _ _ _ (by rw [t.2.1];simp),t.1,z,t.2⟩

end Rule30.Coupler.Beacon
