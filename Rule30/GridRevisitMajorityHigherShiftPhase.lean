import Rule30.GridRevisitMajorityHigherShiftMotion
import Rule30.LampStopBorrowDockPlan

/-! The moving pair becomes the register of a serial arithmetic program. -/
namespace Rule30.Grid.Revisit.Majority.Higher.Shift
open Diagonal.Packets (readAt)
open LampStop.Borrow (later)
open LampStop.Borrow.Script (Job code)
open HiddenTile.Relay (put)
set_option Elab.async false

variable {x : Row} {p j : Int} {b : Bool} {r t d : Nat} {v : List Job}

open LampStop.Borrow.Landing (Plan wire)

theorem Motion.plan (h : Motion x j b r (wire d (code v))) (g : r=0 → x j=false) :
    Plan (run x r) (j-↑r) (phase b r) v d := by
  constructor
  · funext u
    rw [show j-↑r-1=j-1-↑r by omega,later,h.incoming,series,if_neg (by omega),
      Nat.add_sub_cancel_left]
  rw [show j-↑r+1=j+1-↑r by omega,later,Nat.add_zero]
  by_cases l : r=0
  · subst r
    have a := h.live
    rw [g rfl,Bool.false_or] at a
    simp [readAt,run,g rfl,a,even _ (show 0%2=0 from rfl)]
  exact h.state (by omega) (by omega)

theorem Entry.plan (h : Entry x p b (stage r (wire d (code v)))) (g : 0<r) :
    Plan (run x (1+r)) (p+1-↑r) (phase b r) v d := by
  rw [run_add]
  exact h.motion.plan (by omega)

theorem Entry.intervene (h : Entry x p b (stage r (wire d (code v))))
    (l : 0<t) (e : t≤r) (a : Bool) :
    let y := run x (1+t)
    let j := p+1-↑t
    y (j+1)=phase b t ∧ Plan (run (put y (j+1) a) (r-t)) (p+1-↑r) (phase a (r-t)) v d := by
  have s := h.motion.output l e
  rw [Prod.mk.injEq] at s
  dsimp only
  rw [run_add]
  refine ⟨s.2,?_⟩
  have z := ((h.motion.cut e).write s.1 a).plan (by
    intro _
    rw [put,if_neg (by omega)]
    exact s.1)
  rwa [show p+1-↑t-↑(r-t:Nat)=p+1-↑r by omega] at z

end Rule30.Grid.Revisit.Majority.Higher.Shift
