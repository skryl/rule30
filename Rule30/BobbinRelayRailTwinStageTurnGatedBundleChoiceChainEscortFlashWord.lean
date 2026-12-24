import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortFlashRates

/-!
The same guard reads the terminal flag and, if live, the complete next machine instruction.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Escort.Flash
open Two.Residue (Machine)
open Balanced (scale beat)
open Flow.Paths (Point tap localStep)
open Spine (Growing)

open GuardRun (guard)
variable {x : Row} {M : Machine} {i j r a b k : Nat}

def ready (x : Row) (M : Machine) (i : Nat) := load x M (charge M.d*i)
def matchesAt (x : Row) (p : Point) (w : Nat) :=
  ∀ k<54,guard x (probe p k)=(!(bit w k),bit w k)

theorem word (f : ready x M i) (l : i≤j) :
    matchesAt x (strike M.d i j) (Trigger.card M j) := by
  intro k h
  have t := phase (M:=M) l h
  rw [strike,probeAt,pair f (Nat.le_refl _),if_pos rfl,t.1,t.2]

theorem status (f : ready x M i) (l : i≤j) :
    let b := Trigger.card M j==0
    guard x (strike M.d i j)=(!b,b) := by
  rw [strike,pair f (Nat.le_refl _),if_pos rfl]
  have u := phase (M:=M) l (t:=0) (by decide)
  rw [Nat.add_zero] at u
  rw [u.1,u.2,bit,if_pos rfl]

theorem reports (f : ready x M i) (l : i≤j) :
    guard x (strike M.d i j)≠(true,true) ∧ (tap x (strike M.d i j)=false ↔ M.done j) := by
  have e (p : Point) : tap x p=(guard x p).1 := rfl
  rw [e,status f l,←Trigger.zero]
  by_cases a : Trigger.card M j=0 <;> simp [a]

theorem command (f : ready x M i) (s : Small M) (l : i≤j)
    (v : r<M.d) (y : a<Trigger.radix M.d) (z : b<Trigger.radix M.d) :
    matchesAt x (strike M.d i j) (Trigger.address M.d r a b) ↔
      ¬M.done j ∧ r=j%M.d ∧ a=(Charged.line M j).a ∧ b=(Charged.line M j).b := by
  rw [←parse s v y z]
  constructor
  · intro g k w
    exact congrArg Prod.snd ((g k w).symm.trans (word f l k w))
  intro g k w
  rw [g k w]
  exact word f l k w

end Escort.Flash

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
