import Rule30.CopperAriaLayout

/-! All requested ranks give all-time correct stationary decisions on the standard interpreted language. The actual head track and the unbounded command parse are present on the same orbit. -/
namespace Rule30.Copper.Aria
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

open Track.Mirror (tape)
open Refrain (accepts Step)

variable (r x y : Nat)

def observed (j : Nat) : Row :=
  fun i => frame (row r x y) (date r x y j) (i-Chant.base (rig r x y))

theorem active (j : Nat) : live (rig r x y).prog (tape x y) j :=
  fun i _ => (Track.Latch.Script.correct Track.Mirror.program (Track.Mirror.start x y)).ongoing i

theorem beginAt : date r x y 0=0 := starts _ _ _ (adjusted r x y)

theorem head (j : Nat) :
    (iterateSource CTS.next (Scale.initial x y) j).tape.head?=some (value r x y j) :=
  literal _ _ _ j (active r x y _)

theorem raw (j : Nat) : observed r x y j ((clock r x y).tap (j+1))=value r x y j := by
  rw [observed,installed]
  rfl

theorem three (j : Nat) :
    Triple (Scale.initial x y) j ↔
      value r x y j=true ∧ value r x y (j+10)=true ∧ value r x y (j+20)=true := by
  simp only [Triple,High,head r x y,Option.some.injEq]

theorem execution (j : Nat) :
    let c := clock r x y
    let z := observed r x y j
    (∀i v,accepts c (rig r x y).width z i v=true ↔
      j=i ∧ v=(iterateSource CTS.next (Scale.initial x y) j).tape) ∧
      ∃n,0<n ∧ (∀w,Step c (shape Track.Latch.Script.program) z w ↔ w=n) ∧
        date r x y j+(rig r x y).period*n=date r x y (j+1) := by
  unfold observed
  rw [installed]
  exact actual _ _ _ j (active r x y _)

theorem strict (j : Nat) : date r x y j<date r x y (j+1) := by
  obtain ⟨_,n,h,_,e⟩ := execution r x y j
  rw [←e]
  exact Nat.lt_add_of_pos_right (Nat.mul_pos (Unison.bright (rig r x y)) h)

theorem ring (h : x≤y) :
    Watched.Control.First (row r x y) (Chant.due (rig r x y)) ∧
      Bellows.listen (row r x y) (Chant.due (rig r x y)-12) ∧
      ∀t,t<Chant.due (rig r x y)-12 → ¬Bellows.listen (row r x y) t := by
  have z := (supplies r x y).trans (decide_eq_true h)
  rw [installed] at z ⊢
  exact ⟨Chant.first _ _ z,Bellows.first _ _ z⟩

theorem silent (h : y<x) (t : Nat) :
    ¬Watched.alarm.fires (run (row r x y) t) ∧ ¬Bellows.listen (row r x y) t := by
  have z := (supplies r x y).trans (decide_eq_false (Nat.not_le.mpr h))
  rw [installed] at z ⊢
  exact ⟨Chant.silent _ _ z t,Bellows.noReport _ _ z t⟩

theorem decisive :
    Watched.alarm.eventually (row r x y) ↔ Track.Mirror.halts x y := by
  rw [Track.Mirror.decides]
  constructor
  · rintro ⟨t,h⟩
    exact Nat.le_of_not_gt (fun e => (silent r x y e t).1 h)
  exact fun h => ⟨_,(ring r x y h).1.1⟩

end Rule30.Copper.Aria
