import Rule30.LampStopQuintFormula
import Rule30.LampStopQuintPin
import Rule30.LampStopQuintChoice

/-!
Compile a formula into a causal input for the next computation. The two
possible states at the boundary differ only at the branch site. In a
second copy of the experiment that one cell sets the incoming result
without changing any of the pending actions. The time and location do
not depend on the valuation.
-/
namespace Rule30.LampStop.Quint.Formula
open Pulse.Five (Formula)
open Two.Barrington (Cycle rank target)
open Act
set_option Elab.async false
set_option maxHeartbeats 1800000
variable {α : Type}

theorem tailCost (cyc : Cycle) (n : Bool) : (tail (α:=α) cyc n).length≤5 := by
  cases n
  · simp [tail]
  simpa [tail,gate] using short cyc

theorem cost (f : Formula α) (cyc : Cycle) (n : Bool) :
    3*(compile f cyc n).length+5≤20*4^rank f := by
  induction f generalizing cyc n with
  | zero =>
    rw [compile,rank]
    have h := tailCost (α:=α) cyc n
    omega
  | atom x =>
    rw [compile,gate,List.length_map,rank]
    have h := short cyc
    omega
  | neg f ih => exact ih _ _
  | both f g ih jh =>
    let l := (target cyc n).pair.1
    let r := (target cyc n).pair.2
    have h := tailCost (α:=α) cyc n
    have i := Nat.pow_le_pow_right (by decide : 0<(4:Nat)) (Nat.le_max_left (rank f) (rank g))
    have j := Nat.pow_le_pow_right (by decide : 0<(4:Nat)) (Nat.le_max_right (rank f) (rank g))
    have u := ih l false
    have w := ih l.rev false
    have d := jh r false
    have e := jh r.rev false
    dsimp only [l,r] at u w d e
    simp only [compile,List.length_append,rank,Nat.pow_succ]
    omega

def test (f : Formula α) := compile f .a true
def program (f : Formula α) (v : α → Bool) := (test f).map (issue v)
def turns (f : Formula α) := (test f).length

theorem size (f : Formula α) (v : α → Bool) : (program f v).length=turns f := List.length_map _

theorem bound (f : Formula α) : 30*turns f+50≤200*4^rank f := by
  unfold turns test
  have h := cost f .a true
  omega

theorem result (f : Formula α) (v : α → Bool) :
    eval (program f v) 1=branch (f.eval v) := by
  change apply v (compile f .a true) (relabel 3)=_
  rw [correct]
  cases f.eval v <;> rfl

variable {x : Row} {j : Int} {w : List Act} {f : Formula α} {v : α → Bool}

theorem link (h : Fits x j (board j (program f v ++ w) 1)) :
    run x (30*turns f) (j-12*↑(turns f)-4)=f.eval v ∧
    Fits (run x (30*turns f)) (j-12*↑(turns f))
      (board (j-12*↑(turns f)) w (branch (f.eval v))) := by
  have y := run_prefix h
  rw [result,size] at y
  exact ⟨literal y,y⟩

theorem change (h : Fits x j (board j (program f v ++ w) 1)) (d : Bool) :
    Fits (HiddenTile.Relay.put (run x (30*turns f)) (j-12*↑(turns f)-4) d)
      (j-12*↑(turns f)) (board (j-12*↑(turns f)) w (branch d)) :=
  steer (link h).2 d

/-- A fixed literal site for the result on every input. -/
theorem stationary (f : Formula α) (v : α → Bool) :
    run (board (12*↑(turns f)+4) (program f v) 1) (30*turns f) 0=f.eval v := by
  let z : Int := 12*↑(turns f)+4
  have h : Fits (board z (program f v) 1) z (board z (program f v ++ []) 1) := by
    rw [List.append_nil]; exact fun _ _ => rfl
  have e := (link h).1
  rw [show z-12*↑(turns f)-4=0 by unfold z;omega] at e
  exact e

end Rule30.LampStop.Quint.Formula
