import Rule30.CopperGuardTrackSchedule

/-!
At every thinning boundary the next second X is an actual data
record. Its first bit is the complement of the letter. Consuming
the full record writes a fresh packet at the tail.
-/
namespace Rule30.Copper.GuardTrack
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open Weave (Machine start input letter cost stream middle slot)
open Track (machine)
open Queue.Flare.Focus.Path (live)
set_option maxRecDepth 8192

variable (P w : Word) {h : Nat}

theorem readOne (p a : Bool) (u : Word) :
    iterateSource CTS.next (start (table P) (p,a::u)) 8 =
      (⟨slot p,input u++packet P p a⟩ : CTS.Config (source P)) := by
  have e := Code.passBy (p:=Weave.program (table P)) (slot p) (letter a) (input u)
  have m : (letter a).length=8*1 := by cases a <;> rfl
  rw [m,Weave.fixed,Weave.at_letter] at e
  rw [show start (table P) (p,a::u)=
    (⟨slot p,letter a++input u⟩ : CTS.Config (source P)) by rfl]
  exact e

theorem readTwo (p a b : Bool) (u : Word) :
    iterateSource CTS.next (start (table P) (p,a::b::u)) (8+8) =
      (⟨slot p,input u++packet P p a++packet P p b⟩ : CTS.Config (source P)) := by
  have e := Code.passBy (p:=Weave.program (table P)) (slot p) (letter b)
    (input u++packet P p a)
  rw [show (letter b).length=8*1 by cases b <;> rfl,Weave.fixed,Weave.at_letter] at e
  rw [Code.plus,readOne,show input (b::u)=letter b++input u from rfl,List.append_assoc]
  exact e

theorem stage (l : w.length=size h) (i : Nat) (u : i≤h+1) :
    ∃ p a y, (machine P).state (false,w) i=(p,a::sample w i::y) := by
  rcases Nat.eq_or_lt_of_le u with rfl|e
  · obtain ⟨a,b,q⟩ := three P w l
    exact ⟨true,a,[b],q⟩
  obtain ⟨v,g,z,r⟩ := down P w l i (by omega)
  have n := Nat.two_pow_pos (h-i)
  unfold size at z
  have y := r 1
  rw [Nat.mul_one] at y
  match v with
  | a::x::b =>
    have q : sample w i=x := by rw [sample,←y];rfl
    exact ⟨false,a,b,by rw [q,g]⟩
  | [] | [_] => simp only [List.length_cons,List.length_nil] at z;omega

theorem generated (l : w.length=size h) (i : Nat) (u : i≤h+1) :
    ∃ p a y,
      (atCommand P w (rank h i)).tape=input (sample w i::y)++packet P p a ∧
      (atCommand P w (rank h i+8)).tape=input y++packet P p a++packet P p (sample w i) := by
  obtain ⟨p,a,y,g⟩ := stage P w l i u
  have r := boundary P w l i u
  rw [g,atCommand,Queue.Flare.Focus.Path.state] at r
  refine ⟨p,a,y,?_,?_⟩
  · rw [rank,atCommand,Queue.Flare.Focus.Path.state,Code.plus,r,readOne]
  rw [rank,Nat.add_assoc,atCommand,Queue.Flare.Focus.Path.state,Code.plus,r,readTwo]

theorem command (l : w.length=size h) (i : Nat) (u : i≤h+1) :
    ∃ z, (atCommand P w (rank h i)).tape=(!sample w i)::z := by
  obtain ⟨p,a,y,r,_⟩ := generated P w l i u
  rw [r]
  cases sample w i <;> exact ⟨_,rfl⟩

theorem selected (l : w.length=size h) :
    ∃ a b, (atCommand P w (last h)).tape=
      input [chosen w h,b]++packet P true a := by
  obtain ⟨a,b,r⟩ := three P w l
  have e := boundary P w l (h+1) (Nat.le_refl _)
  rw [r,atCommand,Queue.Flare.Focus.Path.state] at e
  refine ⟨a,b,?_⟩
  rw [last,rank,atCommand,Queue.Flare.Focus.Path.state,Code.plus,e,readOne]

end Rule30.Copper.GuardTrack
