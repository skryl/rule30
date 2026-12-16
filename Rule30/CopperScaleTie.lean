import Rule30.CopperScaleLength

/-! Ties use the very same projected digit. With Y equal to zero the necessary first Y record is the permanent divider itself. -/
namespace Rule30.Copper.Scale
open DoubleRelay.Bobbin
open Rotor.Front.Pair.Compass
open Queue.Binary (age body parse elapsed Move)
open Queue.Fast (Clock shape)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Tower.Sentry.Canal hiding extra
open Pulse (Word)
open Ruler (frame)
open Track.Latch.Pair (payload)
open GuardFork (Socket)
open Chant (program)
open Track (Lane Sym)
open Track.Mirror (X Y Letter extra)
open Track.Latch.Script (alphabet controller)
open Track.Latch.Silence (front_pick selected_at)
open Track (Triple High)

set_option Elab.async false
set_option maxRecDepth 6200

open Verse (cells trail word stem packet picked index P)

theorem equalPosition (a : Nat) :
    ∃t,cells a a true=X::(trail a++picked true::t) := by
  rw [cells,Verse.pc,Track.Mirror.split]
  change ∃t,X::(Track.Mirror.variablePart a a ++ Track.Mirror.divider ++
    Track.Mirror.variablePart a a ++ Y::Track.Mirror.fixed true)=X::(trail a++Y::t)
  rw [Track.Mirror.variablePart,Track.Mirror.divider]
  cases h : extra a with
  | zero =>
    simp only [trail,h,List.replicate_zero,List.nil_append,List.cons_append]
    exact ⟨_,rfl⟩
  | succ n =>
    simp only [trail,h,List.append_assoc,List.cons_append,List.replicate_succ (a:=Y)]
    exact ⟨_,rfl⟩

theorem equalSplit (a : Nat) :
    ∃t,word a a true=stem a++(packet (picked true)++t) := by
  obtain ⟨t,w⟩ := equalPosition a
  change ∃t,Track.Latch.input alphabet controller (cells a a true)=_
  rw [w,Verse.form,List.flatMap_append,List.flatMap_cons,stem]
  simp only [List.append_assoc]
  exact ⟨_,rfl⟩

theorem equalHigh (a : Nat) :
    (Track.Latch.view alphabet .even (word a a true))[index a]?=some true := by
  obtain ⟨t,w⟩ := equalSplit a
  have d := Verse.inspect true
  rw [w,Track.Latch.view_append alphabet _ _ (Verse.alignStem _),
    Track.Latch.view_append alphabet (packet (picked true)) t (Verse.align true false),index,
    List.getElem?_append_right (Nat.le_add_right _ _),Nat.add_sub_cancel_left,
    List.getElem?_append_left (List.getElem?_eq_some_iff.mp d).choose,d]

theorem equalDecision (a : Nat) :
    (Verse.step a a true).phase.val=5 ∧ (Verse.step a a true).tape.head?=some true := by
  have d := equalHigh a
  change (Track.pick (Lane.even.stride Verse.A.B) (Lane.even.offset Verse.A.B) _)[_]?=_ at d
  rw [Verse.stride,Verse.offset] at d
  have l : (word a a true).length=2^Verse.depth*Verse.count a a := by
    rw [Verse.count,Nat.mul_succ,←Nat.mul_assoc,show 2^Verse.depth*4=2^(Verse.depth+2) by rw [Nat.pow_add],
      ←Verse.modulus a a true]
    exact (Nat.div_add_mod _ _).symm
  exact Verse.fifth P _ _ _ _ _ l (by unfold Verse.count;omega) d

end Rule30.Copper.Scale
