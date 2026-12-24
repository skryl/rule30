import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainFlowLimit

/-! The marked phases of the reference path move arbitrarily far from the first-low event. Both coordinates are measured from the same entrance. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice.Chain.Flow
open RingScan Carry Shadow.Control Counter Growth Orbit Divide
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

namespace Relay
open Paths Two.Residue

def near (b : Nat) (p q : Point) :=
  p.1≤q.1+b ∧ q.1≤p.1+b ∧ p.2≤q.2+b ∧ q.2≤p.2+b

theorem spread {a b r d m : Nat} (h : 0<a) (hd : 0<d)
    (e : near b (Paths.gate d r) (Paths.marker d a m)) :
    15*r≤2*(cost d*b)+17*b := by
  let s := (a+1)*m+(d+1)
  have v : cost d*r+15*r≤cost d*s+15*(m+1)+b := e.1
  have w : Paths.width d*s≤Paths.width d*r+b := e.2.2.2
  have p : 0<Paths.width d := by unfold Paths.width;omega
  have u : s≤r+b := by
    apply Nat.le_of_not_gt
    intro bad
    have g := Nat.mul_le_mul_left (Paths.width d) (show r+b+1≤s by omega)
    rw [Nat.mul_succ,Nat.mul_add] at g
    have f := Nat.mul_le_mul_right b (show 1≤Paths.width d by omega)
    rw [Nat.one_mul] at f
    omega
  have r' := Nat.mul_le_mul_left (cost d) u
  rw [Nat.mul_add (cost d) r b] at r'
  have t : 2*m+2≤s := by
    have z := Nat.mul_le_mul_right m (show 2≤a+1 by omega)
    unfold s;omega
  omega

theorem unbounded {a d : Nat} (h : 0<a) (hd : 0<d) (b : Nat) :
    ∃i,∀m,¬near b (Paths.gate d (hit d i)) (Paths.marker d a m) := by
  refine ⟨2*(cost d*b)+17*b+1,fun m e => ?_⟩
  have k := spread h hd e
  unfold hit at k
  omega

end Relay

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice.Chain.Flow
