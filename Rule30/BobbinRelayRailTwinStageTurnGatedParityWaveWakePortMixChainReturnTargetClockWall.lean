import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChainReturnTargetClockCert

/-!
Promote the finite prefix check to an exact return of the entire western half-line.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return.Target.Binary.Countdown
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

set_option exponentiation.threshold 1024

variable {x : Row} {f : Op} {w : Bool}

theorem swept (a : west x (-1) 0=supply f w) (t i : Nat) (l : i+2*t<640) :
    west x (-1) t i=(sweep (control f w) t).testBit i := by
  induction t generalizing i with
  | zero =>
    rw [a,supply,if_pos (by omega),sweep]
  | succ t ih =>
    rw [Wave.shift,drift,ih _ (by omega),ih _ (by omega),ih _ (by omega),
      sweep,roll,Nat.testBit_xor,Nat.testBit_or,Nat.testBit_shiftRight,
      Nat.testBit_shiftRight,Nat.add_comm 2 i,Nat.add_comm 1 i]

theorem tailCycle (a : west x (-1) 0=supply f w) (t i : Nat) (l : 384≤i) :
    west x (-1) t (i+32)=west x (-1) t i := by
  induction t generalizing i with
  | zero =>
    rw [a,uniform f w _ (by omega),uniform f w i l,show (i+32)%32=i%32 by omega]
  | succ t ih =>
    rw [Wave.shift,drift,drift,show i+32+2=i+2+32 by omega,show i+32+1=i+1+32 by omega,
      ih _ (by omega),ih _ (by omega),ih _ l]

theorem restored (a : west x (-1) 0=supply f w) :
    west x (-1) 100=west x (-1) 105 := by
  funext i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases l : i<416
    · rw [swept a _ _ (by omega),swept a _ _ (by omega)]
      have e := congrArg (fun k : Nat => k.testBit i) (certificate f w).1
      simpa only [Nat.testBit_mod_two_pow,decide_eq_true l,Bool.true_and] using e
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show 32≤i by omega)
    rw [Nat.add_comm 32 j,tailCycle a _ _ (by omega),tailCycle a _ _ (by omega),ih j (by omega)]

theorem pairWire (x : Row) (t : Nat) :
    wire x 0 0 t=(west x (-1) t 1,west x (-1) t 0) := by
  unfold wire west rail
  rw [show (0:Int)-↑t+(0-2)= -1-↑t+(-↑(1:Nat)) by omega,
    show (0:Int)-↑t+(0-1)= -1-↑t+(-↑(0:Nat)) by omega]

theorem samples (a : west x (-1) 0=supply f w) (i : Nat) (l : i<105) :
    wire x 0 0 i=command (control f w) i := by
  rw [pairWire,swept a _ _ (by omega),swept a _ _ (by omega)]
  rfl

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return.Target.Binary.Countdown
