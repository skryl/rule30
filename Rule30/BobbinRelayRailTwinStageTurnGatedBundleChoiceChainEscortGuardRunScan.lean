import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortGuardRunLive

/-!
Activation launches a single fixed progression. Its samples include two adjacent sites at each turn candidate. The center and every stride are causal.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Escort.GuardRun
open Two.Residue (Machine)
open Balanced (scale beat)
open Flow.Paths (Point tap localStep)
open Spine (Growing)

variable {G d t z v n j r a b : Nat}

def course (G d t z : Nat) :=
  beat G (reach d t z) (scale G*reach d t z+units d*t)

def wall (G d t z : Nat) :=
  beat G (reach d t z+1) (scale G*(reach d t z+1)+units d*t)

def testAt (G d t z : Nat) := Flow.Paths.join (wall G d t z) localGate

def scan (G d r b a j : Nat) := testAt G d (r+d*j) (b+a*j)

theorem origin (G d r b a : Nat) :
    scan G d r b a 0=testAt G d r b := by simp [scan]

theorem translate (h : Clear d t z) (k : Clear d v n) :
    Flow.Paths.join (wall G d t z) (course G d v n)=wall G d (t+v) (z+n) := by
  rw [wall,course,wall,Balanced.sum,(together h k).2,Nat.mul_add (units d)]
  rw [show reach d t z+reach d v n+1=reach d t z+1+reach d v n by omega,
    Nat.mul_add (scale G) (reach d t z+1)]
  congr 1
  omega

theorem stride (h : Clear d r b) (k : Clear d d a) (j : Nat) :
    scan G d r b a (j+1)=Flow.Paths.join (scan G d r b a j) (course G d d a) := by
  rw [scan,scan,Nat.mul_succ,Nat.mul_succ,←Nat.add_assoc,←Nat.add_assoc,
    testAt,testAt,←translate (multiple h k j) k]
  apply Prod.ext <;> dsimp only [Flow.Paths.join] <;> omega

theorem causal (v : 2≤G) (h : Clear d r b) (l : 326940*j≤Launch.horizon G) :
    Junction.link (326940*j,326940*j) (testAt G d r b) := by
  have u := Nat.mul_le_mul_left G (show 3≤reach d r b+1 from Nat.succ_le_succ (positive h))
  rw [testAt,wall,Spine.formula]
  dsimp only [Junction.link,Junction.hop,localStep,Flow.Paths.join,localGate]
  rw [Nat.mul_assoc 123360,Nat.mul_assoc 181116]
  unfold Launch.horizon at l
  refine ⟨by omega,?_⟩
  apply Prod.ext <;> dsimp <;> omega

theorem step (G d a : Nat) : localStep (course G d d a) := Balanced.localBeat ..

end Escort.GuardRun

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
