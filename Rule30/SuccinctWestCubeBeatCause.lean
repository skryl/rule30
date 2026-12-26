import Rule30.SuccinctWestCubeBeat

/-! The emitted high bit is essential both to the later five-zero
word and to the target. The alternative row describes an input
to a local truth table only. -/
namespace Rule30.Succinct.West.Wave.Cube.Four.Clock
open Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight
open Transport
set_option Elab.async false
set_option maxHeartbeats 3800000
set_option maxRecDepth 12000
attribute [local irreducible] Rule30.run

def low := evolve (data false) 3 ^^^ 8

theorem table :
    (evolve low 72).testBit 0=true ∧ (evolve low 74).testBit 3=false ∧
    (evolve (data false) 77).testBit 3=true := by decide +kernel

variable {x y : Row} {k : Nat}

theorem active (h : Ready x k true true true false) :
    First x (date k+10) ∧ run x (date k+12) 5=true := by
  refine ⟨delayed h,?_⟩
  rw [show date k+12=before k+77 by unfold date before;omega,run_add]
  exact (probe (beginAt h) (by decide) 77 3 (by decide)).trans table.2.2

theorem suppressed (h : Start x false)
    (a : ∀i : Int,-72≤i → i≤79 → i≠ -69 → y i=run x 3 i) (b : y (-69)=false) :
    ¬Dock.alarm.fires (run y 72) ∧ run y 74 5=false := by
  have z (i : Nat) (l : i<152) : low.testBit i=y (-72+↑i) := by
    by_cases g : i=3
    · subst i
      rw [show -72+↑(3:Nat)=(-69:Int) by decide,b]
      decide +kernel
    rw [a _ (by omega) (by omega) (by omega),low,Nat.testBit_xor,show 8=2^3 by decide,
      Nat.testBit_two_pow,decide_eq_false (by omega),Bool.xor_false,data]
    exact (probe h (by decide) 3 i (by omega)).symm
  have e : run y 72 0=true := (clock y (-72) _ _ z 72 0 (by decide)).symm.trans table.1
  refine ⟨fun g => ?_,(clock y (-72) _ _ z 74 3 (by decide)).symm.trans table.2.1⟩
  have w : run y 72 0=false := (Dock.fires _).mp g 0 (by decide)
  rw [e] at w
  contradiction

end Rule30.Succinct.West.Wave.Cube.Four.Clock
