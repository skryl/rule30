import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainDispatchPulse

/-!
One isolated event over every inspection date of every admissible lane.
No search, blank initialization or first-hit convention appears in the equivalence.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Dispatch
open Two.Residue (Machine)
open Balanced (Room bank scale beat sampleStage linePort bounded wire channels)

open Flow.Paths (Point tap localStep)
open Charged.Dual.Collision (near far)

variable {M : Machine} {G i k : Nat} {l : Option Nat}

def port (G k : Nat) (l : Option Nat) := Flow.Paths.join (rail G k) (Balanced.wire G l)
def triggered (x : Row) (G k : Nat) (l : Option Nat) := tap x (port G k l)=false

theorem wiring (G k a : Nat) :
    port G k none=far (guardAt G k 0) ∧ port G k (some a)=near (guardAt G k a) := by
  dsimp only [port,Balanced.wire,near,Charged.Dual.Collision.far,guardAt,Flow.Paths.join]
  constructor <;> apply Prod.ext <;> dsimp <;> omega

theorem fixedStep (G k : Nat) (l : Option Nat) :
    port G (k+1) l=Flow.Paths.join (port G k l) (rail G 1) := by
  rw [port,port,rail,rail,rail,Nat.mul_succ, Nat.mul_one]
  rw [←Balanced.sum]
  dsimp only [Flow.Paths.join]
  apply Prod.ext <;> dsimp <;> omega

theorem unique (h : Room M G) (g : 2≤G) (i k : Nat) (v : bounded G l) :
    triggered (start M G i) G k l ↔ k=i ∧ l=linePort M i := by
  unfold triggered
  by_cases e : k=i
  · subst k
    rw [and_iff_right rfl]
    cases l with
    | none =>
      rw [(wiring G i 0).1,(fires h g i (Balanced.positive h)).2,decide_eq_false_iff_not]
      unfold linePort Charged.opcode
      cases M.lookup i <;> simp
    | some a =>
      change a<G at v
      rw [(wiring G i a).2,(fires h g i v).1,bne_eq_false_iff_eq]
      unfold linePort Charged.opcode
      cases M.lookup i with
      | none => simp
      | some z =>
        change z.a+1=a+1 ↔ some a=some z.a
        rw [Option.some.injEq];omega
  cases l with
  | none =>
    rw [(wiring G k 0).1,(idle h g (Balanced.positive h) e).2]
    simp only [e,false_and,Bool.true_eq_false]
  | some a =>
    change a<G at v
    rw [(wiring G k a).2,(idle h g v e).1]
    simp only [e,false_and,Bool.true_eq_false]

theorem stop (h : Room M G) (g : 2≤G) (i k : Nat) :
    triggered (start M G i) G k none ↔ k=i ∧ M.done i := by
  rw [unique h g i k (show bounded G none from Balanced.positive h),eq_comm (a:=none),Balanced.optionData]

end Dispatch

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
