import Rule30.CopperAriaCounterfactual

/-! One isolated intervention at a real returned head invalidates every retained-high parse and prevents all stationary responses. The quiet control uses the swapped input and the same layout. -/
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
open Bellows (terminal)

def experiment (r x y : Nat) := change (row r x y) (date r x y r) (headSite r x y r)
def edited (r x y : Nat) : Row :=
  fun i => experiment r x y (date r x y r) (i-Chant.base (rig r x y)+↑(date r x y r))

variable {r x y : Nat}

theorem point (r x y : Nat) :
    experiment r x y (date r x y r)=
      Copper.flip (run (row r x y) (date r x y r)) (headSite r x y r) := by
  rw [experiment,change,if_neg (Nat.lt_irrefl _),Nat.sub_self]
  rfl

theorem excludes (h : terminal x y r) (w : Word) :
    Refrain.accepts (clock r x y) (rig r x y).width (edited r x y) r (true::w)=false := by
  apply Refrain.veto
  change experiment r x y (date r x y r) (headSite r x y r)≠true
  rw [point,Copper.flip,if_pos rfl,contact h]
  decide

theorem disabled (h : terminal x y r) (t : Nat) :
    ¬Watched.alarm.fires (experiment r x y t) ∧
      ∀i : Nat,experiment r x y (t+13) (0-↑i)=experiment r x y t (0-↑i) := by
  have z := (supplies r x y).trans (decide_eq_true (Bellows.positive h))
  rw [installed] at z
  rw [experiment,authentic h,coincident h,installed]
  exact ⟨veto _ _ z t,unchanged _ _ z t⟩

theorem original (h : terminal x y r) :
    Refrain.accepts (clock r x y) (rig r x y).width (observed r x y r) r singleton=true := by
  apply ((execution r x y r).1 _ _).mpr
  unfold terminal at h
  rw [h]
  exact ⟨rfl,rfl⟩

theorem quietControl (h : x<y) (r t : Nat) :
    ¬Watched.alarm.fires (run (row r y x) t) ∧ ¬Bellows.listen (row r y x) t :=
  silent r y x h t

theorem controlEdit (h : x<y) (r : Nat) :
    Watched.alarm.eventually
      (Copper.flip (run (row r y x) (rig r y x).tick) (Chant.port (rig r y x))) := by
  have z := (supplies r y x).trans (decide_eq_false (Nat.not_le.mpr h))
  rw [installed] at z ⊢
  exact (Unison.receiver _ _).mpr z

end Rule30.Copper.Aria
