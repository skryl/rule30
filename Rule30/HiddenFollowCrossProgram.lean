import Rule30.HiddenFollowCrossAlarm
import Rule30.GridRevisitPhaseWheelProgram

/-!
The timing and payload coordinates enter a common program of
arbitrary two-bit operations. Every truth table selects the same
number of elementary instructions. Both initial coordinates are
produced by the same Rule 30 orbit as the alarm.
-/
namespace Rule30.HiddenFollow.Phase.Cross
open HiddenTile
open HiddenTile.Register (detector)
open Grid.Revisit.PhaseCounter

def machine (a b c : Bool) (u : List Unary.Op) (v : List Wheel.Op) :=
  install (position u.length v.length) (Wheel.west (clock u.length v.length) v) a b c u

variable (a b c : Bool) (u : List Unary.Op) (v : List Wheel.Op)

theorem run_program (s : Nat) :
    let e := (a || b) && c
    detector.fires (run (machine a b c u v) s) ↔
      s=Dock.date (clock u.length v.length) ∧ Wheel.execute v (index e (eval e u))=1 := by
  obtain ⟨h,w⟩ := deliver (position u.length v.length)
    (Wheel.west (clock u.length v.length) v) a b c u
  exact Wheel.trigger (v:=v) rfl h w s

theorem any_map (f : Fin 4 → Fin 4) (s : Nat) :
    let e := (a || b) && c
    detector.fires (run (machine a b c u (Wheel.compile f)) s) ↔
      s=Dock.date (clock u.length 8) ∧ f (index e (eval e u))=1 := by
  have h := run_program a b c u (Wheel.compile f) s
  dsimp only at h
  rw [Wheel.correct,Wheel.size] at h
  exact h

/-- After any two-bit operation the complete western continuation
can have been chosen independently of the input. -/
theorem ready (f : Fin 4 → Fin 4) (j : Int) (w : Row) :
    let e := (a || b) && c
    let z := install j (Wheel.tape j (Wheel.compile f) w) a b c u
    let y := run z (time u.length+21176)
    Wheel.Edge y (j-7480) .a (f (index e (eval e u))) ∧
      ∀r,r<j-7480 → y r=w r := by
  obtain ⟨h,r⟩ := deliver j (Wheel.tape j (Wheel.compile f) w) a b c u
  dsimp only
  rw [run_add]
  exact Wheel.transform f h r

set_option exponentiation.threshold 1800 in
theorem fixed :
    let D := clock u.length v.length
    Restart.Past (machine a b c u v) (Wheel.limit D v.length-4*↑(time u.length)) ∧
    ∀ i,start u.length v.length+44≤i → machine a b c u v i=false := by
  have bnd : Wheel.limit (clock u.length v.length) v.length≤position u.length v.length := by
    unfold position Wheel.limit Wheel.origin Restart.base Dock.port Turn.origin Turn.port Buffer.center
    omega
  constructor
  · intro i l
    rw [machine,west _ _ _ _ _ _ _ (by omega)]
    exact (Wheel.west_finite _ v).underneath bnd _ _ i l
  intro i l
  unfold start at l
  rw [machine,install,Fir.view,wire,Tally.untouched _ _ _ _ _ (.inr (by omega)),
    Bridge.source,if_pos (by omega)]
  have g := Nat.mod_eq_of_lt (Bridge.size a b c)
  rw [←g,Nat.testBit_mod_two_pow,decide_eq_false (by omega),Bool.false_and]

end Rule30.HiddenFollow.Phase.Cross
