import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortWakeDialSignalReport

/-!
A free length parameter lets us shift the row by an exact number of western periods while keeping the rightmost edge in one absolute position.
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

namespace Dial

namespace Signal
open Two.Ray (Table Label)

variable {M : Machine} {G k i : Nat}

def raw (k : Nat) := Reread.tape false false k 0 (22*k+10)
def offsetAt (k i : Nat) := 154*k+634-i
def extent (k : Nat) := Reread.depthAt k 0
def place (k : Nat) : Int := ↑(12186+2932*k : Nat)
def epoch (k i : Nat) := 13+15*(132*k+534-i)
def patch (M : Machine) (G k i : Nat) :=
  Flow.row (raw k) (extent k) (offsetAt k i) 0 (bank M G)

theorem load (v : i≤k) : Supports (raw k) (extent k) (offsetAt k i) i 0 := by
  intro s
  have a : 22*k+10=Turn.back false k 0 := by simp [Turn.back,Stage.rate]
  have t := Reread.prepared false false k 0 (22*k+10) (Nat.le_of_eq a) s
  have q : Turn.front false k 0+(22*k+10)+(3*Turn.speed false+90)=offsetAt k i+i := by
    simp [Turn.front,Turn.speed,offsetAt];omega
  rw [q,←a,Nat.sub_self] at t
  exact t

theorem active (M : Machine) (G : Nat) (v : i≤k) : Active (patch M G k i) M G i :=
  ⟨_,_,_,load v,rfl⟩

theorem west (M : Machine) (G k i z : Nat) :
    patch M G k i (407-↑z)=Flow.film (bank M G) 0 z := by
  rw [patch,Flow.row,Double.config,RingScan.row,if_neg (by omega),Flow.ready,Flow.page,Rec.concat,
    if_neg (by omega)]
  apply congrArg (Flow.film (bank M G) 0)
  omega

theorem east (M : Machine) (G k i : Nat) (z : Int) (g : place k<z) :
    patch M G k i z=false := by
  unfold place at g
  rw [patch,Flow.row,Double.config,RingScan.blank _ _ (by unfold extent Reread.depthAt last Stage.ray;omega)]

end Signal

end Dial

end Escort.Wake

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
