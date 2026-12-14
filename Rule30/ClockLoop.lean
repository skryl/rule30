import Rule30.PhaseLatch
import Rule30.PeriodicChannel

/-!
Autonomous control by a phase bit on a periodic stream. A clock chooses
between two delays, is read back to a trit, written into a clock and
flipped, forever. Changing one physical bit at any even checkpoint
switches the order of the delays and changes every later aligned sample.
-/
namespace Rule30.ClockLoop
open Channel PhaseLatch

def enter := [write,token 1]
def leave := [token 5,read]
def turn := leave ++ enter
def seed := cyclic 0 (reg true) (enter ++ leave)
def duration (b : Bool) : Nat := if b then 1524 else 1548
def shift (b : Bool) : Int := if b then -736 else -712

theorem backgrounds :
    (∀ i < 0, seed (i-2260) = seed i) ∧ ∀ i ≥ 16, seed i = false :=
  cyclic_tails _ _ _

theorem prepare (b : Bool) : Pass enter (reg b) (clock (!b)) 780 := by
  cases b
  · exact (write_ok false).pass.comp (all_steps 1 false).pass
  · exact (write_ok true).pass.comp (all_steps 1 true).pass

theorem start : Endless (run seed 780) (-380) (clock false) turn := by
  have h : Endless seed 0 (reg true) (enter++leave) := endless _ _ (by decide)
  exact h.rotate (prepare true)

theorem ordinary (b : Bool) :
    Pass turn (clock b) (clock (!b)) (duration b) := by
  cases b
  · exact ((all_steps 5 false).pass.comp (read_ok false).pass).comp (prepare false)
  · exact ((all_steps 5 true).pass.comp (read_ok true).pass).comp (prepare true)

/-- A one-cell change in the low phase gives the high-phase timing
and still closes the loop. No other site needs to be initialized again. -/
theorem altered : Fits (token 5) ((clock false).flip 26) (clock true) 42 :=
  by decide +kernel

theorem changed : Pass turn ((clock false).flip 26) (clock false) 1524 :=
  (altered.pass.comp (read_ok true).pass).comp (prepare true)

theorem early : Fits (token 5) (clock false) ⟨40,0xfc710fc710⟩ 42 :=
  by decide +kernel

variable {x : Row} {j : Int} {b : Bool}

theorem turn_step (h : Endless x j (clock b) turn) :
    Endless (run x (duration b)) (j+shift b) (clock (!b)) turn := by
  have z := h.next (ordinary b)
  rwa [show j+↑(duration b)-↑(span turn) = j+shift b by
    rw [show span turn = 2260 by rfl]
    cases b <;> simp [duration,shift] <;> omega] at z

theorem two (h : Endless x j (clock b) turn) :
    Endless (run x 3072) (j-1448) (clock b) turn := by
  have z := turn_step (turn_step h)
  rw [← run_add,show duration b+duration (!b) = 3072 by cases b <;> decide,
    show j+shift b+shift (!b) = j-1448 by
      cases b <;> simp [shift] <;> omega, Bool.not_not] at z
  exact z

theorem many (h : Endless x j (clock b) turn) (k : Nat) :
    Endless (run x (3072*k)) (j-1448*↑k) (clock b) turn := by
  induction k with
  | zero => simpa [run]
  | succ k ih =>
    rw [Nat.mul_succ,run_add,show j-1448*↑(k+1) = j-1448*↑k-1448 by omega]
    exact two ih

theorem aligned (h : Endless x j (clock b) turn) (k : Nat) :
    run x (3072*k) (j-1448*↑k+26) = b :=
  ((many h k 0).reg 26 (by change 26 < 40; decide)).symm.trans (tap b).1

theorem checkpoints (k : Nat) :
    let t := 780+3072*k
    let j : Int := -380-1448*↑k
    Endless (run seed t) j (clock false) turn ∧
    run seed t (j+26) = false ∧ run seed (t+1548) (j-712+26) = true := by
  dsimp only
  rw [run_add seed (780+3072*k),run_add seed 780]
  have z := many start k
  exact ⟨z,aligned start k,((turn_step z 0).reg 26 (by decide)).symm.trans (tap true).1⟩

theorem sooner (h : Endless x j (clock false) turn) :
    run x 504 (j-230) = false ∧ run (flipAt x (j+26)) 504 (j-230) = true := by
  have unchanged := (h 1).next early
  have forced := (h.flip 26 1).next altered
  rw [show j-230 = j+↑(12*42:Nat)-↑(token 5).len+↑(26:Nat) by
    rw [show (token 5).len = 760 by rfl]; omega]
  exact ⟨(unchanged.reg 26 (by decide)).symm.trans (by decide),
    (forced.reg 26 (by decide)).symm.trans (tap true).1⟩

/-- A single counterfactual intervention still has an effect at the same
time and site on the two runs, arbitrarily many periods into the future. -/
theorem retention (h : Endless x j (clock false) turn) (k : Nat) :
    let t := 3072*(k+1)
    let i := j-1448*↑(k+1)+26
    run x t i = false ∧ run (flipAt x (j+26)) t i = true := by
  have first := (h.flip 26).next changed
  have second := turn_step first
  rw [← run_add,show 1524+duration false = 3072 by decide,
      show j+↑(1524:Nat)-↑(span turn)+shift false = j-1448 by
        rw [show span turn = 2260 by rfl,shift]; simp; omega] at second
  refine ⟨aligned h (k+1),?_⟩
  dsimp only
  rw [Nat.mul_succ, Nat.add_comm, run_add,
    show j-1448*↑(k+1)+26 = j-1448-1448*↑k+26 by omega]
  exact aligned second k

end Rule30.ClockLoop
