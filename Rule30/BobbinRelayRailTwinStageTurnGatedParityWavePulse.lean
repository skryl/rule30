import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveProgram

/-!
No further program is needed. The physical output is recovered every fourth tick, and opposite outputs never coincide on the output rail.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

variable {x : Row} {o : Int} {t : Nat}

theorem block (h : west x o t=band t) (s : Nat) :
    west x o (t+s)=band (t+s) := by
  induction s with
  | zero => exact h
  | succ s ih => rw [←Nat.add_assoc,shift,ih,advance]

theorem signal (h : west x o t=band t) :
    rail x o (t+1) 1=(band t 1 ^^ rail x o t 1) := by
  rw [update,h,(clock _).1,Bool.false_or]

theorem four (h : west x o t=band t) : rail x o (t+4) 1=rail x o t 1 := by
  rw [show t+4=t+3+1 by omega,signal (block h 3),signal (block h 2),
      signal (block h 1),signal h,offset (t+1),offset t]
  cases band (t+1) 1 <;> cases band t 1 <;> cases rail x o t 1 <;> rfl

theorem repeats (h : west x o t=band t) (s : Nat) :
    rail x o (t+4*s) 1=rail x o t 1 := by
  induction s with
  | zero => rfl
  | succ s ih => rw [Nat.mul_succ,←Nat.add_assoc,four (block h (4*s)),ih]

theorem paired {y : Row} (h : west x o t=band t) (g : west y o t=band t) (s : Nat) :
    rail x o (t+s) 1=rail y o (t+s) 1 ↔ rail x o t 1=rail y o t 1 := by
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [←Nat.add_assoc,signal (block h s),signal (block g s)]
    exact Bool.xor_right_inj.trans ih

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave
