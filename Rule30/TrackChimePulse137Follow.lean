import Rule30.TrackChimePulse137Step

namespace Rule30.TrackChime.Pulse137
open Rule30.DoubleRelay.Bobbin.Track hiding frame
open Rule30.DoubleRelay.Bobbin
open Rule30.HiddenTile.Ivy.Fifo (Word)
open Rule30.Quick.Seven.Library
open Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 1024
set_option maxRecDepth 6000
open Weave (Machine State)
open Rally (sel spread)
open FanIn (pop Spike)

/-! The modular constraint follows actual surviving ones at
all positions, even if a lower one is deleted in this sweep. -/

def EmptyLane (v : Word) := ∀i : Nat,i%137=0 → v[i]?≠some true

theorem pushed (p a b : Bool) (j : Nat) (h : (push p a b)[j]?=some true) :
    (a=true ∧ j=0) ∨ (b=true ∧ j=69) := by
  have l : j<(push p a b).length := by
    apply Classical.byContradiction
    intro z
    rw [List.getElem?_eq_none (by omega)] at h
    contradiction
  rw [(facts p a b).2] at l
  have q : j<138 := by split at l <;> cases b <;> simp at l <;> omega
  exact (by decide +kernel : ∀x y z : Bool,∀k : Fin 138,
    (push x y z)[k.val]?=some true → (y=true ∧ k.val=0) ∨ (z=true ∧ k.val=69))
    p a b ⟨j,q⟩ h

theorem follow (p : Bool) (v : Word) (j : Nat) (h : (M.turn (p,v)).2[j]?=some true) :
    ∃i : Nat,v[i]?=some true ∧ i%137=(2*j)%137 := by
  induction v using thin.induct generalizing j with
  | case1 =>
    rw [show (M.turn (p,[])).2=[] from rfl,List.getElem?_nil] at h
    contradiction
  | case2 a =>
    have t : (M.turn (p,[a])).2=[if p then false else a] := by cases p <;> rfl
    rw [t] at h
    cases j with
    | zero =>
      refine ⟨0,?_,rfl⟩
      cases p
      · exact h
      simp at h
    | succ j => simp at h
  | case3 a b v ih =>
    rw [pair] at h
    dsimp only at h
    by_cases z : j<(push p a b).length
    · rw [List.getElem?_append_left z] at h
      rcases pushed _ _ _ _ h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact ⟨0,rfl,rfl⟩
      exact ⟨1,rfl,rfl⟩
    rw [List.getElem?_append_right (by omega)] at h
    obtain ⟨i,s,u⟩ := ih _ h
    refine ⟨i+2,s,?_⟩
    rw [(facts p a b).2] at u z
    split at u <;> simp_all only [if_true,if_false] <;> omega

theorem carries (p : Bool) (v : Word) (h : EmptyLane v) : EmptyLane (M.turn (p,v)).2 := by
  intro j q l
  obtain ⟨i,a,b⟩ := follow p v j l
  exact h i (by omega) a

theorem first_set (v : Word) (l : 0<pop v) : v[lead v]?=some true := by
  induction v with
  | nil => contradiction
  | cons t v ih =>
    cases t
    · rw [lead,List.getElem?_cons_succ]
      exact ih (by simpa [pop] using l)
    rfl

theorem no_set (v : Word) (h : pop v=0) : v=Z v.length := by
  induction v with
  | nil => rfl
  | cons t v ih =>
    cases t
    · rw [List.length_cons,Z,List.replicate_succ]
      exact congrArg (false::·) (ih (by simpa [pop] using h))
    simp [pop] at h

end Rule30.TrackChime.Pulse137
