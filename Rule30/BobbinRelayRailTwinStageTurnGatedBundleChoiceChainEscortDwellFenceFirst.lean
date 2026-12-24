import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortDwellFencePump

/-! A decision to leave the common path must be the first positive test. Even a controller chosen separately on each return is too small once that return is long enough. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

namespace Chain.Escort.Dwell.Fence
open Two.Residue (Machine)
open Balanced (beat)
open Flow.Paths (Point)

open Spine.Atlas (Sensor)
variable {M : Machine} {x : Row} {d i j w k r n : Nat}

def firstAt (s : Sensor n Packet) (u : Nat → Packet) (k : Nat) :=
  s.hit u k ∧ ∀a<k,¬s.hit u a

def horizon (d r n : Nat) := cutoff r+n*charge d

def accurate (x : Row) (d i j w r : Nat) (s : Sensor n Packet) :=
  ∃k, Spine.On 3 (place d i j w (21+k)) ∧ firstAt s (feed x d i j w r) k

theorem early (f : ready x M i) (s : Sensor n Packet)
    (a : firstAt s (feed x M.d i j w r) k) : 21+k < horizon M.d r n := by
  have e : ∀m,cutoff r-21≤m →
      feed x M.d i j w r (m+charge M.d)=feed x M.d i j w r m :=
    fun m l => periodic f j w r m (by omega)
  apply Nat.lt_of_not_ge
  intro c
  unfold horizon at c
  have b : 21≤cutoff r := by unfold cutoff layers;omega
  obtain ⟨v,y,_,z⟩ := previous s e (measures M.pos).2.2.2.1 k (by omega) a.1
  exact a.2 v y z

theorem limit (f : ready x M i) (l : i≤j)
    (s : Sensor n Packet) (a : accurate x M.d i j w r s) :
    distance M.d j w < horizon M.d r n := by
  obtain ⟨k,b,v⟩ := a
  rw [←(line M.pos l).mp b]
  exact early f s v

theorem excludes (f : ready x M i) (l : i≤j) (v : horizon M.d r n≤j)
    (s : Sensor n Packet) (w : Nat) : ¬accurate x M.d i j w r s := by
  intro e
  have p := (long M.pos (show 0<j by unfold horizon cutoff layers at v;omega) w).2
  exact Nat.not_lt_of_le (Nat.le_trans v p) (limit f l s e)

end Chain.Escort.Dwell.Fence

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
