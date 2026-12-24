import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortWakeFixed
import Rule30.TrackFrontWakeResult

/-!
Extract a Rule 30 synchronizing word from the western stock at all fifteen residual ticks. The table has one small index per tick and is checked by reduction.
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

variable {x : Row} {a : Int} {u : Nat}

/-- At residual tick u the represented interval has shifted u sites west. -/
def bits : Nat → Nat
  | 0 => Bundle.plate false
  | k+1 => (bits k >>> 2) ^^^ ((bits k >>> 1) ||| bits k)

def copy (x : Row) (a : Int) :=
  ∀k : Nat,k<1120 → x (a-↑k)=(Bundle.plate false).testBit k

theorem packed (h : copy x a) (u k : Nat) (l : k+2*u<1120) :
    Rule30.run x u (a-u-k)=(bits u).testBit k := by
  induction u generalizing k with
  | zero => simpa [Rule30.run,bits] using h k (by omega)
  | succ u ih =>
    rw [Rule30.run,Rule30.step,bits,Nat.testBit_xor,Nat.testBit_or,Nat.testBit_shiftRight,
      Nat.testBit_shiftRight,show a-↑(u+1:Nat)-↑k-1=a-u-↑(k+2:Nat) by omega,
      show a-↑(u+1:Nat)-↑k+1=a-u-↑k by omega,
      show a-↑(u+1:Nat)-↑k=a-u-↑(k+1:Nat) by omega,
      ih (k+2) (by omega),ih (k+1) (by omega),ih k (by omega)]
    simp [localRule,Nat.add_comm]

private def pick (u : Nat) := [36,2,6,0,12,1,8,1,6,8,1,14,9,10,5][u]?.getD 0

private theorem table : ∀u : Fin 15,
    let k := pick u.val
    k≤36 ∧ (bits u.val).testBit (k+2)=false ∧ (bits u.val).testBit (k+1)=true ∧
      (bits u.val).testBit k=false := by
  decide +kernel

theorem phase (h : copy x a) (l : u<15) :
    ∃i : Int,a-52≤i ∧ i≤a-2 ∧ Key (Rule30.run x u) i := by
  let k := pick u
  have r : k≤36 ∧ (bits u).testBit (k+2)=false ∧ (bits u).testBit (k+1)=true ∧
      (bits u).testBit k=false := table ⟨u,l⟩
  refine ⟨a-u-↑(k+2:Nat),by omega,by omega,?_⟩
  rw [Key,show a-↑u-↑(k+2:Nat)+1=a-u-↑(k+1:Nat) by omega,
    show a-↑u-↑(k+2:Nat)+2=a-u-↑k by omega,
    packed h _ _ (by omega),packed h _ _ (by omega),packed h _ _ (by omega)]
  exact r.2

end East

end Escort.Wake

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
