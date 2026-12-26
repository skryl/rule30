import Rule30.SuccinctWestCubeFourRead
import Rule30.SuccinctWestCubeWire

/-! The physical cell at site five holds the control u at the decision.
Twelve ticks later it holds q XOR (u AND v AND e). In the local truth
table the dependence on the computed site is exact, even with all
other input sites held fixed. -/
namespace Rule30.Succinct.West.Wave.Cube.Four
open Transport
open Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight
set_option Elab.async false
set_option maxHeartbeats 7200000
set_option maxRecDepth 10000
attribute [local irreducible] Rule30.run

def edge (u v e q : Bool) := seed u v e q >>> 3
def Gate (x : Row) (u v e q : Bool) := View 23 25 x (-72) (edge u v e q)
def signal (u v e q : Bool) (j : Nat) := evolve (pulse 23 25 (edge u v e q)) j

def feed (a : Nat) (z : Bool) := if a.testBit 7=z then a else a ^^^ 128
theorem fed (a : Nat) (z : Bool) (i : Nat) :
    (feed a z).testBit i=if i=7 then z else a.testBit i := by
  unfold feed
  by_cases b : a.testBit 7=z
  · rw [if_pos b]
    split
    · subst i;exact b
    rfl
  rw [if_neg b,show 128=2^7 by decide,Nat.testBit_xor,Nat.testBit_two_pow]
  by_cases l : i=7
  · subst i
    cases g : a.testBit 7 <;> cases z <;> simp_all
  simp [l,Ne.symm l]

theorem controls : ∀u v e q z,
    (evolve (feed (signal u v e q 64) z) 13).testBit 0=(q ^^ !z) ∧
    (evolve (feed (signal u v e q 65) z) 12).testBit 0=(q ^^ z) := by
  decide +kernel

theorem delivered : ∀u v e q,(signal u v e q 77).testBit 0=(q ^^ (u && v && e)) := by
  decide +kernel

variable {x y : Row} {u v e q : Bool}

theorem update (h : Gate x u v e q) : run x 77 5=(q ^^ (u && v && e)) :=
  (probe h (by decide) 77 0 (by decide)).trans (delivered u v e q)

theorem input (h : Gate x u v e q) (j : Nat) (l : j≤65)
    (a : ∀i : Int,-72+↑j≤i → i≤82-↑j → i≠ -65+↑j → y i=run x j i) :
    run y (77-j) 5=(evolve (feed (signal u v e q j) (y (-65+↑j))) (77-j)).testBit 0 := by
  have z (i : Nat) (b : i<2*(77-j)+1) :
      (feed (signal u v e q j) (y (-65+↑j))).testBit i=y (-72+↑j+↑i) := by
    rw [fed]
    split
    · subst i
      congr 1
      omega
    rw [a _ (by omega) (by omega) (by omega),signal]
    exact (probe h (by decide) j i (by omega)).symm
  rw [clock y (-72+↑j) _ _ z (77-j) 0 (by omega)]
  congr 1
  omega

theorem upstream (h : Gate x u v e q)
    (a : ∀i : Int,-8≤i → i≤18 → i≠ -1 → y i=run x 64 i) :
    run y 13 5=(q ^^ !(y (-1))) := by
  have m : ∀i : Int,-72+↑(64:Nat)≤i → i≤82-↑(64:Nat) → i≠ -65+↑(64:Nat) → y i=run x 64 i :=
    fun i b d g => a i (by omega) (by omega) (by omega)
  have f := input h 64 (by decide) m
  rw [show -65+↑(64:Nat)=(-1:Int) by decide,show 77-64=13 by decide] at f
  exact f.trans (controls u v e q (y (-1))).1

theorem downstream (h : Gate x u v e q)
    (a : ∀i : Int,-7≤i → i≤17 → i≠0 → y i=run x 65 i) :
    run y 12 5=(q ^^ y 0) := by
  have m : ∀i : Int,-72+↑(65:Nat)≤i → i≤82-↑(65:Nat) → i≠ -65+↑(65:Nat) → y i=run x 65 i :=
    fun i b d g => a i (by omega) (by omega) (by omega)
  have f := input h 65 (by decide) m
  rw [show -65+↑(65:Nat)=(0:Int) by decide,show 77-65=12 by decide] at f
  exact f.trans (controls u v e q (y 0)).2

end Rule30.Succinct.West.Wave.Cube.Four
