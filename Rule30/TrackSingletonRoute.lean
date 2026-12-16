import Rule30.TrackSingletonBoard

/-! Existence, exclusion, and first occurrence on the same initial row.
The index used to mark canonical visits remains external. -/
namespace Rule30.TrackSingleton
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock)
open Queue.Tower.Sentry.Canal
open DoubleRelay.Bobbin
open DoubleRelay.Bobbin.Track
open TrackBeacon (Word tip queue)
set_option Elab.async false

variable (q : Clock) {P w : Word} {H k : Nat}

theorem liveOnly (hP : 0<P.length) (e : lamp q P w k (sender q w).x) :
    Weave.Stops (machine P).compile (false,w) := by
  rcases accepted q hP ((physical ..).mp e) with h|⟨_,_,_,h⟩ <;> exact h.terminal

theorem reaches (a : Approaches P w) (hP : 0<P.length) :
    (∃k,lamp q P w k (sender q w).x) ↔ Weave.Stops (machine P).compile (false,w) := by
  refine ⟨fun ⟨_,e⟩ => liveOnly q hP e,fun h => ?_⟩
  obtain ⟨k,f⟩ := (a h).warning hP
  exact ⟨k,(physical ..).mpr (warn q f).1⟩

theorem earliest (a : Approaches P w) (hP : 0<P.length) (h : Ends (boundary P w) H) :
    30≤H ∧ lamp q P w (H-30) (sender q w).x ∧
      ∀j,j<H-30 → ¬lamp q P w j (sender q w).x := by
  have l := (train q a hP h).1
  refine ⟨l,(physical ..).mpr ((train q a hP h).2 30 (Or.inl rfl)).1,?_⟩
  intro j u e
  have := (exact q a hP h (k:=j) (by omega)).mp ((physical ..).mp e)
  omega

theorem times (j k : Nat) (h : j<k) :
    tick q P w j<tick q P w k := by
  apply Nat.mul_lt_mul_of_pos_left _ q.positive
  suffices date q P w j<date q P w k by
    rw [←absolute,←absolute q P w k] at this
    omega
  induction k with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with e|e
    · rw [e];exact advance ..
    exact Nat.lt_trans (ih e) (advance ..)

theorem triple (a : Approaches P w) (hP : 0<P.length) (h : Ends (boundary P w) H) :
    30≤H ∧ tick q P w (H-30)<tick q P w (H-20) ∧ tick q P w (H-20)<tick q P w (H-10) ∧
    ∀d,d=30 ∨ d=20 ∨ d=10 →
      let k := H-d
      let t := tick q P w k
      run (sender q w).x t (q.tap (3*H+1)+↑t)=false ∧
        (queue P w k).head?=some true := by
  have f := train q a hP h
  refine ⟨f.1,times q _ _ (by omega),times q _ _ (by omega),?_⟩
  intro d hd
  obtain ⟨u,g,b⟩ := f.2 d hd
  have z := (scene ..).mp ((physical ..).mpr u)
  rw [g] at z
  exact ⟨z,b⟩

end Rule30.TrackSingleton
