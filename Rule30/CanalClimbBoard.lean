import Rule30.CanalClimbPlan

/-! Each cell on the initial row belongs to at most one input.
The first active block determines all observations to the west.
Later blocks can be written independently. -/
namespace Rule30.CanalClimb.Choice
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open QueueVeto.Contact
open CanalClimb.Return

def board (m : Nat) (v : Nat → Bool) : List Nat → Row
  | [] => stock m
  | i::l => fun j => if j≤pin i then
      (if v i then input i true j else stock m j) else board m v l j

def request (v : Nat → Bool) : List Nat → Option Nat
  | [] => none
  | i::l => if v i then some i else request v l

variable {m k : Nat} {d : Int} {l : List Nat} {v : Nat → Bool}

theorem Plan.last (h : Plan m d l) : d<pin m := by
  induction h with
  | nil b => exact b
  | cons b _ _ t => omega

theorem Plan.bounds (h : Plan m d l) (k : Nat) (e : k∈l) :
    d<pin k ∧ k<m := by
  induction h with
  | nil => contradiction
  | @cons d i l a _ q ih =>
    rcases List.mem_cons.mp e with rfl|z
    · have r := q.last
      exact ⟨a,by unfold pin at r;omega⟩
    have b := ih z
    exact ⟨by omega,b.2⟩

theorem Plan.shared (h : Plan m d l) (v : Nat → Bool) (j : Int) (e : j≤d) :
    board m v l j=stock m j := by
  cases h with
  | nil => rfl
  | @cons d i l w s _ =>
    simp only [board,if_pos (show j≤pin i by omega)]
    cases a : v i with
    | false => rfl
    | true => exact (if_neg (by omega : ¬j=pin i)).trans (s j e)

theorem Plan.pass {i : Nat} (p : Plan m d (i::l)) (h : v i=false) :
    board m v (i::l)=board m v l := by
  cases p with
  | cons _ _ q =>
    funext j
    simp only [board,h,Bool.false_eq_true,if_false]
    split
    · exact (q.shared v j (by assumption)).symm
    rfl

theorem Plan.outcome (p : Plan m d l) (v : Nat → Bool) :
    match request v l with
    | none => board m v l=stock m
    | some i => On (board m v l) i := by
  induction p with
  | nil => rfl
  | @cons d i l a e q ih =>
    rw [request]
    cases h : v i with
    | true =>
      simp only [if_true]
      constructor
      · intro j r
        simp only [board,if_pos (show j≤pin i by omega),h,if_true]
        exact (raised i).1 _ r
      simp only [board,if_pos (Int.le_refl (pin i)),h,if_true]
      exact (raised i).2
    | false =>
      rw [Plan.pass (.cons a e q) h]
      exact ih

theorem absent (v : Nat → Bool) (l : List Nat) :
    request v l=none ↔ ∀ i∈l, v i=false := by
  induction l with
  | nil => simp [request]
  | cons i l ih => cases h : v i <;> simp [request,h,ih]

theorem Plan.detector (p : Plan m d l) (v : Nat → Bool) :
    (∃ t,three (board m v l) 0 t) ↔ ∃ i∈l,v i=true := by
  have a := p.outcome v
  cases e : request v l with
  | none =>
    rw [e] at a
    rw [show board m v l=stock m from a]
    exact ⟨fun ⟨t,h⟩ => False.elim (disabled _ _ h),
      fun ⟨i,f,t⟩ => False.elim (by rw [(absent v l).mp e i f] at t;contradiction)⟩
  | some i =>
    rw [e] at a
    have q : On (board m v l) i := a
    refine ⟨fun _ => ?_,fun _ => ⟨_,q.alarm.1.1⟩⟩
    apply Classical.byContradiction
    intro g
    have z := (absent v l).mpr (fun j r => Bool.eq_false_iff.mpr (fun b => g ⟨j,r,b⟩))
    rw [e] at z
    contradiction

end Rule30.CanalClimb.Choice
