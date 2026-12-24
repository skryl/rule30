import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainChargedDualCollisionGate

/-!
The guard result reaches the moving contact ten ticks later and fifteen
rays farther than the separated sign protocol. These changes are fixed
and absorbed by the subsequent bounded shift.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Charged
open Two.Residue

namespace Dual

namespace Collision

open Flow.Paths (Point localStep)
open Tag.Return.Needle (stamp localStamp)

variable {M : Machine} {G i d a r k j m n : Nat} {x : Row} {p : Point}

def skew : Point := (10,15)
def relay (x : Row) (G d a r k : Nat) (p : Point) :=
  ∃ n s,trainAt x G d a r k n s ∧
    p=Flow.Paths.join (strike (probe G d a r k n)) (pad d s)

theorem released (h : Room M G) (f : Live x M G i) :
    relay x G M.d (line M i).a (i%M.d) i p ↔
    p=Flow.Paths.join (Flow.Paths.join (output G M.d (line M i).a (i%M.d) i (M.next i))
      (post M.d (i%M.d))) skew := by
  rw [←adjusted]
  have r : strike (probe G M.d (line M i).a (i%M.d) i (count M i)) =
      Flow.Paths.join (court G M.d (line M i).a (i%M.d) i (count M i)) skew := by
    rfl
  constructor
  · rintro ⟨n,s,t,e⟩
    obtain ⟨rfl,rfl⟩ := (readout h f).mp t
    rw [e,r,shift]
  intro e
  exact ⟨_,_,(readout h f).mpr ⟨rfl,rfl⟩,by rw [e,r,shift]⟩

def trimPoint (G d r : Nat) :=
  Flow.Paths.join (30840*G-(796+15*d),45279*G-1135)
    (Flow.Paths.join (extra (G-lag d r)) (stamp G (skip d r-3) 0))

theorem trimOK (u : 2*d≤G) (r : Nat) :
    localStep skew ∧ localStep (trimPoint G d r) := by
  refine ⟨by unfold localStep;decide,merge ?_ (merge (localExtra _) (localStamp ..))⟩
  dsimp only [localStep];omega

theorem releaseOK (d r : Nat) (s : Bool) :
    localStep (far (watch (lag d r))) ∧ localStep (1,0) ∧
    localStep (15*d-1,0) ∧ localStep (pad d s) := by
  exact ⟨merge (localPair d r s).1 (by unfold localStep;decide),by unfold localStep;decide,Nat.zero_le _,(localPair d r s).2.2.2.2.2.1⟩

def carrier (G d a r k m : Nat) := Flow.Paths.join (rack G d a r k m) skew
def runout (G d a r k n t : Nat) :=
  Flow.Paths.join (Flow.Paths.join (carrier G d a r k n) (trimPoint G d r)) (stamp G 0 t)

theorem cleared (v : 0<d) (u : 2*d≤G) (a r k n t : Nat) :
    runout G d a r k n t=lineUp G d a r k n t := by
  dsimp only [runout,carrier,trimPoint,lineUp,trim,bridge,skew,Flow.Paths.join]
  apply Prod.ext <;> dsimp <;> omega

theorem contactAt (G d a r k y t : Nat) (u : Point) :
    signal G d (Flow.Paths.join u skew) y=carrier G d a r k t ↔
      signal G d u y=rack G d a r k t := by
  rw [signal,shift,carrier,identical]
  rfl

end Collision

end Dual

end Charged

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
