import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChainReturnTargetFusionSpread

/-!
The settled pair synchronizes precisely the prefix used later to compare third-register phases.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return.Target.Binary.Countdown.Fusion
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

variable {x : Row} {o d : Int} {t k m : Nat} {u v : Bool}

theorem offset (p : Delivers x o d t clock m) (s r : Nat) (l : 20*s+r≤m) :
    Delivers x o d (t+20*s) clock r := by
  intro j h
  rw [Nat.add_assoc,p _ (by omega),clock,clock,show (20*s+j)%5=j%5 by omega]

theorem fill (q : Fits x o d t 27 (record u v)) (p : Delivers x o d t clock (20*k)) :
    Prefix x o d (t+20*k) (min width (27+k)) (expanded u v) := by
  induction k with
  | zero => exact firstWord q
  | succ k ih =>
    have z := ih (fun j l => p j (by omega))
    let m := min (width-1) (27+k)
    have y : Prefix x o d (t+20*k) m (expanded u v) :=
      fun i l => z i (by unfold m at l;omega)
    have a := spread y (offset p k 20 (by omega)) (by unfold m width;omega)
      (by unfold m width;omega)
    rw [Nat.mul_succ,←Nat.add_assoc,
      show min width (27+(k+1))=m+1 by unfold m width;omega]
    exact a

theorem charged (q : Fits x o d t 27 (record u v))
    (p : Delivers x o d t clock (20*k)) (l : 6153≤k) :
    Prefix x o d (t+20*k) width (expanded u v) := by
  have z := fill q p
  rw [Nat.min_eq_left (by unfold width;omega)] at z
  exact z

theorem original (q : Fits x o d t 27 (record u v))
    (p : Delivers x o d t clock (20*k)) :
    Fits x o d (t+20*k) 27 (record u v) := by
  rw [show 20*k=5*(4*k) by omega] at p ⊢
  obtain ⟨a,b,h,r⟩ := countdown q p
  have e : a=u ∧ b=v := by
    unfold number at h
    cases a <;> cases b <;> cases u <;> cases v <;> simp [Bool.toNat] at h ⊢ <;> omega
  rw [e.1,e.2] at r
  exact r

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return.Target.Binary.Countdown.Fusion
