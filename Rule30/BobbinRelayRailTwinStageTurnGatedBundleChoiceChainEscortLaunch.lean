import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortCatchFinish

/-!
Carry the program phase itself at the common meeting. The represented argument equals the front count and selects its own physical frame.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Escort
open Two.Residue (Machine)
open Balanced (Room bank scale beat linePort bounded payment Active)
open Flow.Paths (Point tap localStep)
open Junction (repeatable invoice)
open Spine (Growing)

namespace Launch

variable {M : Machine} {x y : Row} {G i k v n t r : Nat}

def horizon (G : Nat) := 113000*G
def home (x : Row) := Flow.Relay.move x (0,8702)

def Loaded (x : Row) (M : Machine) (G i : Nat) :=
  ∃y A r t, Active y M G A ∧ Tandem.cost G*r≤t ∧ t+i=Tandem.cycle G*r+A ∧
    r%M.d=i%M.d ∧ x=home (Flow.Relay.move y (Tandem.point G r t))

def Live (x : Row) (M : Machine) (G i : Nat) := horizon G≤i ∧ Loaded x M G i

theorem moves (x : Row) (p : Point) :
    Flow.Relay.move (home x) p=home (Flow.Relay.move x p) := by
  rw [home,home,Flow.Relay.joined,Flow.Relay.joined]
  rw [show Flow.Paths.join (0,8702) p=Flow.Paths.join p (0,8702) by simp [Flow.Paths.join,Nat.add_comm]]

theorem origin (f : Active x M G i) (z : i%M.d=0) : Loaded (home x) M G i := by
  refine ⟨x,i,0,0,f,by simp,by simp,by simp [z],?_⟩
  simp [Flow.Relay.move,Tandem.point,Flow.startView]

theorem advance (f : Loaded x M G i) (e : v+n=scale G*k+i)
    (b : (i+k)%M.d=n%M.d) :
    Loaded (Flow.Relay.move x (beat G k v)) M G n := by
  obtain ⟨y,A,r,t,a,l,m,z,rfl⟩ := f
  refine ⟨y,A,r+k,t+(Tandem.cost G*k+v),a,?_,?_,?_,?_⟩
  · rw [Nat.mul_add];omega
  · rw [Nat.mul_add]
    have u : Tandem.cycle G*k=Tandem.cost G*k+scale G*k := by rw [Tandem.cycle,Nat.add_mul]
    rw [u]
    omega
  · rw [Nat.add_mod,z,←Nat.add_mod,b]
  rw [moves,Flow.Relay.joined,←Tandem.shape,Tandem.sum]

theorem present (h : Room M G) (f : Loaded x M G i) :
    ∃y r,r%M.d=i%M.d ∧ Tag.Return.Fresh y (Catch.shifted M G r) i ∧ x=home y := by
  obtain ⟨y,A,r,t,a,l,m,z,rfl⟩ := f
  exact ⟨_,r,z,Catch.fresh h a l m,rfl⟩

end Launch

end Escort

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
