import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainTandemBranch

/-!
The second probe times the return from an ordinary Rule 30 low.
Its test never compares positions, ticks or completed strides.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Tandem
open Two.Residue (Machine)
open Balanced (Room bank scale beat linePort bounded payment Active)
open Flow.Paths (Point tap localStep)
open Junction (repeatable invoice)
open Spine (Growing)

variable {M : Machine} {x y : Row} {G d i a c t : Nat} {b : Bool}

def left (G d : Nat) (b : Bool) (i : Nat) := if b then d*i else d*phase G i
def Live (x y : Row) (M : Machine) (G i : Nat) (b : Bool) :=
  repeatable x M G i ∧ Active y M G (left G M.d b i)

def report (y : Row) (G d : Nat) (b : Bool) (a c k t : Nat) :=
  Charged.First (fun r => tap y (probe G d b a c k r)) t

theorem ledger (G d i R : Nat) (b : Bool) :
    cycle G*(R+d*coarse G i)+d*i =
    cycle G*(R+drift G d b i)+left G d b i := by
  have y := identity G d i
  cases b <;> simp only [drift,left,Bool.false_eq_true,if_false,if_true,Nat.mul_add] <;> omega

theorem available (h : Room M G) (i a c t : Nat) :
    cost G*(reach G M.d a c i t+drift G M.d b i)≤common G M.d a c i t := by
  have d := h.1
  have p := M.pos
  have v := Nat.mul_le_mul_right i (show M.d≤scale G by unfold scale;omega)
  have k := Nat.mul_le_mul_left (scale G)
    (show i≤reach G M.d a c i t by unfold reach outward;omega)
  have u := identity G M.d i
  have q : cost G*(M.d*coarse G i)≤M.d*i := by
    rw [cycle,Nat.add_mul] at u
    omega
  cases b <;> simp only [drift,common,Bool.false_eq_true,if_false,if_true,cycle,
    Nat.add_mul,Nat.mul_add] <;> omega

theorem reads (h : Room M G) (f : Live x y M G i b) (a c : Nat) (l : t≤i) :
    tap y (probe G M.d b a c i t)=(t != i) := by
  have e := ledger G M.d i (reach G M.d a c i t) b
  have z := Nat.mul_le_mul_left M.d l
  rw [probe,threshold h f.2 (available h i a c t) (by unfold common;omega)]
  apply Bool.eq_iff_iff.mpr
  simp only [common,bne_iff_ne]
  constructor
  · intro q a
    exact q (by subst t;exact e)
  intro q a
  exact q (Nat.eq_of_mul_eq_mul_left M.pos (by omega))

theorem observed (h : Room M G) (f : Live x y M G i b) (a c : Nat) :
    report y G M.d b a c i t ↔ t=i := Charged.earliest (fun _ l => reads h f a c l)

end Tandem

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
