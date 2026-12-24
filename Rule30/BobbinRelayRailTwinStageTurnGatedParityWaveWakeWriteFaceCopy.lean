import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakeWriteFaceNand

/-!
A second physical output preserves each old tap one tick later, two lanes farther east and complemented. These copies cannot coincide with a higher tap.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Write.Face
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

variable {x : Row} {o d : Int} {T p t : Nat}

theorem latch (a : Toggle x o d T p) (l : T≤t) :
    rail x o (t+1) (d+1)=(rail x o t d || rail x o t (d+1)) := by
  have w := tick x o t (d-1)
  rw [show d-1+2=d+1 by omega,show d-1+1=d by omega,(a t l).2,Bool.false_xor] at w
  exact w

theorem high (a : Toggle x o d T p) (l : T+p+1≤t) : rail x o t (d+1)=true := by
  obtain ⟨s,u,v,y⟩ : ∃s,T≤s ∧ s≤T+p ∧ rail x o s d=true := by
    cases e : rail x o T d with
    | true => exact ⟨T,Nat.le_refl _,by omega,e⟩
    | false => exact ⟨T+p,by omega,Nat.le_refl _,by rw [(a T (by omega)).1,e];rfl⟩
  have z : s+1≤t := by omega
  clear l
  induction z with
  | refl => rw [latch a u,y,Bool.true_or]
  | step q ih =>
    rw [latch a (Nat.le_trans (Nat.le_trans u (Nat.le_succ _)) q),ih,Bool.or_true]

theorem copied (a : Toggle x o d T p) (l : T+p+1≤t) :
    rail x o (t+1) (d+2)=(!rail x o t d) := by
  rw [tick,high a l,Bool.true_or,Bool.xor_true]

theorem gap {d' : Int} {U q : Nat} (a : Toggle x o d T p)
    (b : Toggle x o d' U q) (l : d<d') : d+2<d' := by
  let s := T+p+1+U
  have h : T+p+1≤s := by unfold s;omega
  have v := b s (by unfold s;omega)
  by_cases e : d+1=d'
  · rw [←e,high a (show T+p+1≤s+q by omega),high a h] at v
    exact False.elim (by simp at v)
  by_cases z : d+2=d'
  · rw [show d'-1=d+1 by omega,high a h] at v
    exact False.elim (by simp at v)
  omega

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Write.Face
