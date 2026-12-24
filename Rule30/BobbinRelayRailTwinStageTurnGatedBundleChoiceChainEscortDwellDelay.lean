import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortDwellInitial

/-!
The delay scan follows one fixed stride. Its five raw samples per group have a unique first high.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Escort.Dwell
open Two.Residue (Machine)
open Balanced (scale beat)
open Flow.Paths (Point tap localStep)
open Spine (Growing)

variable {d i j m h : Nat} {M : Machine} {x : Row} {p : Point}

def budget (d : Nat) := 14*stride d-40
def pace (d : Nat) := beat 3 (stride d) (budget d)
def hop (d : Nat) := ((pace d).1-31665,(pace d).2-46413)
def atSlot (d i j m : Nat) := Flow.Paths.join (hit d i j)
  (beat 3 (stride d*m) (budget d*m))
def spot (h : Nat) := Flow.Paths.join (Flash.wall h 0) pin
def sample (p : Point) (h : Nat) := Flow.Paths.join p (spot h)
def pulse (x : Row) (p : Point) (h : Nat) := lane h ∧ tap x (sample p h)=true

theorem expense (d m : Nat) : budget d*m+40*m=14*(stride d*m) := by
  rw [←Nat.add_mul,budget,Nat.sub_add_cancel (by unfold stride;omega),Nat.mul_assoc]

theorem sampleAt (d i j m h : Nat) :
    sample (atSlot d i j m) h=Flow.Paths.join
      (beat 3 (frame d i j+offset d m h)
        (14*frame d i j+charge d*i+budget d*m+14*h)) pin := by
  rw [sample,spot,atSlot,hit,Flash.wall,Flash.wall,Nat.add_zero,
    ←Balanced.associating,Balanced.sum,Balanced.sum,offset,Nat.add_assoc (frame d i j)]

theorem tested (f : ready x M i) (j : Nat) (t : 0<m) (v : m<1152*M.d) (u : lane h) :
    tap x (sample (atSlot M.d i j m) h)=true ↔
      ¬M.done j ∧ m=delay M j ∧ h=key M j := by
  have c := expense M.d m
  have b := (bounds u).2
  rw [sampleAt,lamp f _ (by unfold offset;omega),slot i j v (by omega),flag,if_neg (by omega),
    ←Trigger.zero]
  rw [show ∀b : Bool,(1==b.toNat)=b by decide]
  simp [and_assoc]

theorem advance (d i j m : Nat) :
    atSlot d i j (m+1)=Flow.Paths.join (atSlot d i j m) (pace d) := by
  rw [atSlot,atSlot,pace,Balanced.associating,Balanced.sum,Nat.mul_succ,Nat.mul_succ]

theorem beginAt (d i j : Nat) :
    Flow.Paths.join (strike d i j) (hop d)=atSlot d i j 1 := by
  have b : Flow.Paths.join GuardRun.gate (hop d)=pace d := by
    rw [hop,pace,Spine.formula]
    apply Prod.ext <;> dsimp only [Flow.Paths.join,GuardRun.gate,stride] <;> omega
  rw [strike,Balanced.associating,b,atSlot,Nat.mul_one,Nat.mul_one]
  rfl

end Escort.Dwell

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
