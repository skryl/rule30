import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortDwellFencePacket
import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainSpineAtlasSensor

/-! A finite-state test on periodic packets must report within one period per state, or never. The state at the start of this interval is unconstrained. -/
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
variable {α : Type} {n K P : Nat} {u : Nat → α} {s : Sensor n α}

theorem shift (e : ∀m,K≤m → u (m+P)=u m) (a b t : Nat) :
    u (K+a*P+t)=u (K+b*P+t) := by
  have p (c : Nat) : u (K+c*P+t)=u (K+t) := by
    induction c with
    | zero => simp
    | succ c ih =>
      rw [Nat.succ_mul,show K+(c*P+P)+t=K+c*P+t+P by omega,e _ (by omega),ih]
  exact (p a).trans (p b).symm

theorem echo (e : ∀m,K≤m → u (m+P)=u m) (a b : Nat)
    (v : s.state u (K+a*P)=s.state u (K+b*P)) (t : Nat) :
    s.state u (K+a*P+t)=s.state u (K+b*P+t) := by
  induction t with
  | zero => exact v
  | succ t ih =>
    rw [←Nat.add_assoc,←Nat.add_assoc,Sensor.state,Sensor.state,ih,shift e a b t]

theorem previous (s : Sensor n α) (e : ∀m,K≤m → u (m+P)=u m) (p : 0<P)
    (k : Nat) (l : K+n*P≤k) (y : s.hit u k) :
    ∃j,j<k ∧ k≤j+n*P ∧ s.hit u j := by
  obtain ⟨a,b,w,h,q⟩ := Cascade.duplicate n (fun k => (s.state u (K+k*P)).val)
    (fun k => (s.state u (K+k*P)).isLt)
  have g := Nat.mul_lt_mul_of_pos_right w p
  have z := Nat.mul_le_mul_right P h
  let t := k-(K+b*P)
  have m : k=K+b*P+t := by unfold t; omega
  refine ⟨K+a*P+t,by omega,by omega,?_⟩
  rw [m] at y
  rw [Sensor.hit,echo (s:=s) e a b (Fin.ext q) t,shift e a b t]
  exact y

end Chain.Escort.Dwell.Fence

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
