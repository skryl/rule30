import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortBeaconWide

/-!
Start the common return directly from the first high pin.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Escort.Beacon
open Two.Residue (Machine)
open Balanced (scale beat)
open Flow.Paths (Point tap localStep)
open Spine (Growing)
open Dwell (Supported ready lane key delay frame hit strike atSlot span beta base charge tape cost frames place distance length origin initialFrame pin)

variable {M : Machine} {i j k r d : Nat} {x : Row} {p q : Point}

def target (p : Point) (k : Nat) := Flow.Paths.join p (beat 3 k (12*k))

/-- At most eighteen consecutive samples of the same ray cadence. -/
def mark (x : Row) (p q : Point) :=
  ∃k, 0<k ∧ k≤18 ∧ q=target p k ∧ high x q=true

inductive Poll (x : Row) (d : Nat) : Point → Point → Prop
  | take {p q} : mark x p q → Poll x d p q
  | pass {p q} : (∀a, ¬mark x p a) → Poll x d (Flow.Paths.join p (Dwell.pace d)) q →
      Poll x d p q

def poll (x : Row) (d : Nat) (p q : Point) :=
  Poll x d (Flow.Paths.join p (Dwell.hop d)) q

theorem actual (d i j r k : Nat) :
    target (Dwell.atSlot d i j r) k=Dwell.place d i j r k := by
  rw [target,Dwell.atSlot,Dwell.hit,Flash.wall,Balanced.sum,Balanced.sum]
  rfl

theorem illuminated (f : Dwell.ready x M i) (j : Nat)
    (z : 0<r) (b : r<1152*M.d) (t : k≤18) :
    high x (Dwell.place M.d i j r k)=true ↔
      ¬M.done j ∧ r=Dwell.delay M j ∧ k=Dwell.key M j := by
  have := Dwell.balance M.d i j r k
  rw [high,Dwell.place,Dwell.lamp f _ (by omega),
    show Dwell.frames M.d i j r k=Dwell.frame M.d i j+Dwell.offset M.d r k by
      unfold Dwell.frames Dwell.offset;omega,Dwell.slot i j b (by omega),Dwell.flag,if_neg (by omega),
    ←Trigger.zero,show ∀b : Bool,(1==b.toNat)=b by decide]
  simp [and_assoc]

theorem spotted (s : Supported M) (f : Dwell.ready x M i)
    (z : 0<r) (b : r<1152*M.d) (u : ¬M.done j) :
    mark x (Dwell.atSlot M.d i j r) q ↔ r=Dwell.delay M j ∧ q=stage M i j (Dwell.key M j) := by
  constructor
  · rintro ⟨k,_,p,rfl,w⟩
    rw [actual] at w ⊢
    obtain ⟨_,rfl,rfl⟩ := (illuminated f j z b p).mp w
    exact ⟨rfl,rfl⟩
  rintro ⟨e,rfl⟩
  subst r
  obtain ⟨v,w⟩ := Dwell.bounds (s.2.2 j u).1
  exact ⟨Dwell.key M j,by omega,w,(actual ..).symm,(illuminated f j z b w).mpr ⟨u,rfl,rfl⟩⟩

end Escort.Beacon

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
