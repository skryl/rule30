import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChainReturnTargetFusionCanopy

/-!
After a common finite settling interval the fourth control cycles on the one physical row. The index of the two higher bits gives the phase in a 24-tick word.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return.Target.Binary.Countdown.Fusion
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Fourth
open Rule30.Transit.Wake (Rail Armed)
def turn (d e : Bool) := d.toNat+2*e.toNat
def gap := 24*5733981

def drive (c d e : Bool) (j : Nat) := (pulses c).testBit ((6*turn d e+j)%24)

def Settled (x : Row) (c d e : Bool) :=
  Armed x 24 (↑(address c)) ∧
    ∀j : Nat, Carrier.ray x j (↑(address c)-2) = drive c d e j

variable {x : Row} {c d e : Bool} {w : Nat}

theorem base (p : EpochFork.Holds x EpochFork.Bank.width (EpochFork.Bank.word c d e)) :
    EpochFork.Holds (Carrier.ray x (6*(4-turn d e))) EpochFork.Bank.width
      (EpochFork.Bank.word c false false) := by
  have q := EpochFork.Bank.states p (4-turn d e)
  have r : EpochFork.Bank.count d e (4-turn d e)=(false,false) := by
    cases d <;> cases e <;> rfl
  rw [r] at q
  exact q

theorem fix (q : Checked c w)
    (p : EpochFork.Holds x EpochFork.Bank.width (EpochFork.Bank.word c false false)) :
    EpochFork.Holds (Carrier.ray x (24*5733980)) (address c) w := by
  obtain ⟨a,b,h,_⟩ := q
  exact EpochFork.force (by rw [a];exact p) b h (by decide) (by decide)
    (by cases c <;> decide) (by cases c <;> decide)

theorem settledRail (q : Checked c w) (p : EpochFork.Holds x (address c) w) :
    Rail x 24 (↑(address c)) :=
  p.extend.certify (by decide) (by decide) (q.2.2.2.1 _)

theorem control (q : Checked c w) (p : EpochFork.Holds x (address c) w) (j : Nat) :
    Carrier.ray x j (↑(address c)-2)=(pulses c).testBit (j%24) := by
  have g := (settledRail q p).before
  obtain ⟨r,s⟩ := q.2.2.2.2 ⟨j%24,by omega⟩
  have e := ((p.initial.go (j%24)).known (address c-2) r).trans s
  have h : 2≤address c := by cases c <;> decide
  rw [show (↑(address c-2:Nat):Int)=↑(address c)-2 by omega] at e
  have a := (g.multiple (j/24)).repeat (j%24) (↑(address c)-2) (by omega)
  rw [show j%24+24*(j/24)=j by omega] at a
  exact a.trans e

theorem settle (q : Checked c w)
    (p : EpochFork.Holds x EpochFork.Bank.width (EpochFork.Bank.word c d e)) :
    Settled (Carrier.ray x (gap+48)) c d e := by
  have g := fix q (base p)
  have t : turn d e≤3 := by cases d <;> cases e <;> decide
  have a : gap+48=6*(4-turn d e)+24*5733980+(6*turn d e+48) := by unfold gap;omega
  rw [a,Carrier.add x _ (6*turn d e+48),Carrier.add x _ (24*5733980)]
  refine ⟨(settledRail q g).arm _ (by omega),?_⟩
  intro j
  rw [←Carrier.add _ (6*turn d e+48) j,control q g,drive,
    show (6*turn d e+48+j)%24=(6*turn d e+j)%24 by omega]

end Fourth

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return.Target.Binary.Countdown.Fusion
