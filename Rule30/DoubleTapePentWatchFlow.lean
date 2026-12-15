import Rule30.DoubleTapePentWatchRepeat
import Rule30.DoubleTapePentUniversal

/-! Each stage verdict becomes one stationary event, with no external
clock or false positives on intermediate ticks. The stream of
query bits generally requires an infinite western input. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Watch
open Ruler Routing.Op Two.Feedback.Control
set_option Elab.async false


open Rule30.Two
open Reach.First.Flow (Stages answers)
open Circuit (request)
variable {α : Type}

def plan (f : Stages α) (v : α → Bool) : Program :=
  fun i => ask (Flow.marked f i) (Barrington.read v (Flow.pin f i))

def test (f : Stages α) (v : α → Bool) (b : Bool) := row (plan f v) (request b)
def date (f : Stages α) (h : Nat) := 19698*Flow.count f h

theorem equivalent (f : Stages α) (v : α → Bool) (q : State) (i : Nat) :
    state (plan f v) q i=Stream.state (Flow.stream f v) q i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [step,ih,Stream.state]
    exact ask_action _ _ _

theorem query (f : Stages α) (v : α → Bool) (j : Int) :
    test f v false j≠test f v true j ↔ j= -2 := Stream.single _ _

theorem events {f : Stages α} {v : α → Bool} {a : Nat → Bool}
    (u : answers f v a) (b : Bool) (t : Nat) :
    alarm.fires (run (test f v b) t) ↔ ∃ h,t=date f h ∧ a h=b := by
  rw [test,report]
  constructor
  · rintro ⟨i,ti,e,k⟩
    obtain ⟨h,rfl⟩ := (Flow.mark f i).mp e
    rw [equivalent,Flow.state u] at k
    exact ⟨h,ti,k⟩
  rintro ⟨h,rfl,w⟩
  refine ⟨Flow.count f h,rfl,(Flow.mark _ _).mpr ⟨_,rfl⟩,?_⟩
  rwa [equivalent,Flow.state u]

open Barrington.Uniform (values)
open Reach.First.Global (stages accepted_iff)
open Ray (Table)
variable {m : Nat}

def machine (p : Table m) (s : Ray.State m) (b : Bool) := test stages (values p s) b

theorem exact_time (p : Table m) (s : Ray.State m) (b : Bool) (t : Nat) :
    alarm.fires (run (machine p s b) t) ↔
      ∃ d,t=date stages d ∧ (Universal.ready p s d ↔ b=true) := by
  rw [machine,events (Reach.First.Global.answers p s)]
  apply exists_congr
  intro d
  rw [Bool.eq_iff_iff,accepted_iff]
  rfl

theorem eventually (p : Table m) (s : Ray.State m) :
    Halts (Two.step p) (stopped p) s ↔ alarm.eventually (machine p s true) := by
  rw [Universal.halts,Detector.eventually]
  simp only [Universal.sample,exact_time]
  exact ⟨fun ⟨d,h⟩ => ⟨_,d,rfl,h⟩,fun ⟨_,d,_,h⟩ => ⟨d,h⟩⟩

theorem bound (d : Nat) : date stages d≤19698*(6+(d+1)*(d+1)+2*(d+1)) := by
  have u := Reach.First.Global.size d
  rw [date,Flow.counted]
  omega

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Watch
