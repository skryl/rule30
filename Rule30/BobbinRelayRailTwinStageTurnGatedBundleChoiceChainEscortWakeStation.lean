import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortWakeDecode

/-!
Two permanently fixed cells report the ray coordinate after a front discharge, with a linear bound on elapsed observation time. The observer performs the reverse passes.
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

variable {M : Machine} {x : Row} {G i s N : Nat} {p : Point}

def station (x : Row) (t : Nat) : Tape := fun u => sample x 408 (t+u)

theorem registered (h : Room M G) (f : Active x M G 0) (l : s≤N) :
    estimate (sample x (408+s)) (length G M.d) N=s := by
  apply learnt _ _ l
  · rw [mismatch,read,read,show (408:Int)+↑s-↑(s+length G M.d:Nat)=(408:Int)-↑(Balanced.period G M.d)
      by rw [width];unfold length;omega,show (408:Int)+↑s-↑s=(408:Int) by omega,
      prior h f,low h f]
    rfl
  intro z v
  rw [mismatch,read,read,show (408:Int)+↑s-↑(z+length G M.d:Nat)=(408:Int)+↑s-↑z-↑(Balanced.period G M.d)
    by rw [width];unfold length;omega,west h f _ (by omega)]
  simp

theorem placed (x : Row) (l : p.1≤p.2) :
    station x p.1=sample (Flow.Relay.move x p) (408+↑(p.2-p.1:Nat)) := by
  funext t
  dsimp only [station,sample,Flow.Relay.move]
  rw [Flow.resumed,Flow.resumed,show (408:Int)+↑(p.2-p.1:Nat)+↑p.1-↑p.2=(408:Int) by omega,
    show (408:Int)+↑(p.2-p.1:Nat)+1+↑p.1-↑p.2=(408+1:Int) by omega]

/-- The depth budget is the start date itself. No prior bound on the input is needed. -/
def rayAt (x : Row) (G d t : Nat) := t+estimate (station x t) (length G d) t

theorem fixedPair (h : Room M G) (f : Active (Flow.Relay.move x p) M G 0)
    (l : p.1≤p.2) (r : localStep p) :
    rayAt x G M.d p.1=p.2 := by
  unfold localStep at r
  rw [rayAt,placed x l,registered h f (by omega)]
  omega

theorem linear (x y : Row) (G d t : Nat)
    (p : ∀u,t≤u → u≤2*t+length G d → sample x 408 u=sample y 408 u) :
    rayAt x G d t=rayAt y G d t := by
  apply congrArg (t+·)
  apply short
  intro u l
  exact p (t+u) (by omega) (by omega)

end Escort.Wake

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
