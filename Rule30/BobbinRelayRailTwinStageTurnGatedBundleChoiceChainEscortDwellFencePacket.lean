import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortDwellFenceFace

/-! Even at intermediate ticks the observation extends from minus infinity through a fixed margin beyond the return path. This packet grants a full stride of lookahead. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

namespace Chain.Escort.Dwell.Fence
open Two.Residue (Machine)
open Balanced (beat)
open Flow.Paths (Point)

variable {M : Machine} {x : Row} {d i j w m r k : Nat}

def layers (r : Nat) := (r+740520)/543348+1
def cutoff (r : Nat) := 12343*layers r

abbrev Packet := Fin 370260 → Nat → Bool

def packet (x : Row) (d i j w r m : Nat) : Packet := fun u z =>
  Rule30.run (Flow.Relay.move x (place d i j w m)) u.val (408+↑r+↑u.val-↑z)

theorem literal (x : Row) (d i j w r m : Nat) (u : Fin 370260) (z : Nat) :
    let p := place d i j w m
    packet x d i j w r m u z=Rule30.run x (p.1+u.val)
      (408+↑p.1-↑p.2+↑r+↑u.val-↑z) := by
  dsimp only [packet,Flow.Relay.move]
  rw [Flow.resumed]
  exact congrArg (Rule30.run _ _) (by omega)

theorem repeats (f : ready x M i) (j w r m : Nat) (l : cutoff r≤m) :
    packet x M.d i j w r m=packet x M.d i j w r (m+charge M.d) := by
  funext u z
  apply Spine.Atlas.cone _ _ _ (same f j w m (layers r) l)
  have := u.isLt
  unfold layers
  omega

/-- The first reading of a live return is at m = 21. -/
def feed (x : Row) (d i j w r k : Nat) := packet x d i j w r (21+k)

theorem periodic (f : ready x M i) (j w r k : Nat) (l : cutoff r≤21+k) :
    feed x M.d i j w r (k+charge M.d)=feed x M.d i j w r k := by
  rw [feed,feed,←Nat.add_assoc]
  exact (repeats f j w r _ l).symm

theorem increment (d i j w m : Nat) :
    let p := place d i j w m
    place d i j w (m+1)=(p.1+370260,p.2+543348) := by
  rw [more,speed.2]
  rfl

end Chain.Escort.Dwell.Fence

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
