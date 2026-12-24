import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortWakeEastLast

/-!
For each proposed site, the presence of a one and a finite prescribed run of zeros tests that it is the last one. The pattern length is independent of both the input and the observed epoch.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Escort.Wake
open Two.Residue (Machine)
open Balanced (Room bank scale beat linePort bounded payment Active)
open Flow.Paths (Point tap localStep)
open Junction (repeatable invoice)
open Spine (Growing)

namespace East
open Rule30.TrackFront.Wake (Tile Key mass trim margin)

variable {M : Machine} {x : Row} {G d i j : Nat} {z e : Int}

/-- A uniform absolute upper bound for the eastern edge when j≥i. -/
def cap (G d j : Nat) := 12186+2932*(d*j)+length G d*j

def horizon (G d : Nat) (z : Int) := wait G d (z+1) 1

def through (G d : Nat) (z : Int) : Int :=
  max z (max (border G d (z+1) 1 + 1) (cap G d (horizon G d z)))

def test (x : Row) (G d : Nat) (z : Int) :=
  x z=true ∧ ∀a,z<a → a≤through G d z → x a=false

theorem accepted (f : Last x z) (G d : Nat) : test x G d z :=
  ⟨f.1,fun a l _ => f.2 a l⟩

theorem before (h : Room M G) (f : Active x M G i)
    (r : test (row x G M.d i j) G M.d z) : j<horizon G M.d z := by
  apply Nat.lt_of_not_le
  intro u
  apply missing h f (a:=z+1) (p:=1) (by decide) u
  intro a l b
  have v : border G M.d (z+1) 1 + 1≤through G M.d z :=
    by unfold through;omega
  rw [r.2 _ (by omega) (by omega),r.2 _ (by omega) (by omega)]

def target (M : Machine) (G i j : Nat) :=
  row (Spine.rowAt M G i) G M.d (M.d*i) j

theorem bounded (_h : Room M G) (l : i≤j) :
    ∃e,e≤↑(cap G M.d j) ∧ Last (target M G i j) e := by
  have u := Nat.mul_le_mul_left M.d l
  exact ⟨_,by unfold cap address initialEnd Flow.length;omega,endpoint M G i j⟩

theorem exactTest (h : Room M G) (l : i≤j) :
    test (target M G i j) G M.d z ↔ Last (target M G i j) z := by
  refine ⟨?_,fun f => accepted f G M.d⟩
  intro c
  have f : Active (Spine.rowAt M G i) M G (M.d*i) := Balanced.loadedRow ..
  have u := Nat.le_of_lt (before h f c)
  have v := Nat.mul_le_mul_left M.d u
  have w := Nat.mul_le_mul_left (length G M.d) u
  obtain ⟨e,b,t⟩ := bounded h l
  have q : ↑(cap G M.d (horizon G M.d z))≤through G M.d z :=
    by unfold through;omega
  have a : e≤through G M.d z := by unfold cap at b q;omega
  rcases Int.lt_trichotomy e z with y|y|y
  · have x := t.2 _ y
    rw [c.1] at x
    contradiction
  · rwa [←y]
  have x := c.2 _ y a
  rw [t.1] at x
  contradiction

theorem identify (h : Room M G) (l : i≤j) :
    test (target M G i j) G M.d z ↔ z=↑(address G M.d i j) :=
  (exactTest h l).trans ⟨fun a => unique a (endpoint M G i j),by
    rintro rfl
    exact endpoint M G i j⟩

end East

end Escort.Wake

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
