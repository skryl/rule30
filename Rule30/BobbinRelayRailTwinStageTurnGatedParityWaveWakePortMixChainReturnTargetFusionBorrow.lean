import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChainReturnTargetFusionLow

/-!
The same six-tick arithmetic law on both physical routes. The live lower pair raises a borrow precisely at zero.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return.Target.Binary.Countdown.Fusion
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Fourth

def carry (c d e f : Bool) : Nat → Bool
  | 0 => f
  | j+1 => carry c d e f j ^^ drive c d e j

def encoded (d e f : Bool) := (4-turn d e)%4+4*f.toNat

def wordAt (x : Row) (c : Bool) :=
  encoded (x (↑(EpochFork.address c))) (x (↑(EpochFork.far c))) (x (↑(address c)))

def Receives (x : Row) (c d e : Bool) :=
  if c then Link x (e ^^ d)
  else Transmission x 2 (d && e) ∧ Transmission x 5 (d ^^ e)

def Advance (x : Row) (c d e : Bool) :=
  let j := (↑(address c) : Int)
  let z := x (↑(EpochFork.Bank.probe 3))
  let y := Carrier.ray x 6
  x 65=c ∧ x (↑(EpochFork.address c))=d ∧ x (↑(EpochFork.far c))=e ∧
  z=isZero d e ∧ Receives x c d e ∧
  y (↑(EpochFork.address c))=(!d) ∧ y (↑(EpochFork.far c))=(e ^^ d) ∧
  Act y j (x j ^^ z) ∧ wordAt y c=(wordAt x c+7)%8

variable {x : Row} {c d e : Bool}

theorem trace (q : Joint x c d e) (n : Nat) :
    Carrier.ray x n (↑(address c))=carry c d e (x (↑(address c))) n := by
  induction n with
  | zero => rw [Transit.Wake.start,carry]
  | succ i ih => rw [q.2.1.write i,ih,q.2.2,carry]

theorem borrow (q : Joint x c d e) :
    Carrier.ray x 6 (↑(address c))=(x (↑(address c)) ^^ isZero d e) := by
  have r : ∀a b h f : Bool,carry a b h f 6=(f ^^ isZero b h) := by decide +kernel
  rw [trace q,r]

theorem receives (q : Joint x c d e) : Receives x c d e := by
  cases c
  · exact halfAdder q
  exact link q

theorem advance (q : Joint x c d e) : Advance x c d e := by
  have tr := EpochFork.Bank.visit q.1
  have first := (EpochFork.Bank.carry q.1).1
  have second := (EpochFork.Bank.carry q.1).2.1
  have h := EpochFork.Bank.carry (EpochFork.Bank.tick q.1)
  have z : x (↑(EpochFork.Bank.probe 3))=isZero d e := by
    rw [tr.display 3]
    cases c <;> cases d <;> cases e <;> decide
  refine ⟨tr.same.1,first,second,z,receives q,h.1,h.2.1,?_,?_⟩
  · rw [z]
    exact action (q.2.1.later 6) (borrow q)
  rw [wordAt,wordAt,h.1,h.2.1,borrow q,first,second]
  have eq : ∀a b f : Bool,
      encoded (!a) (b ^^ a) (f ^^ isZero a b)=(encoded a b f+7)%8 := by decide +kernel
  exact eq _ _ _

end Fourth

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return.Target.Binary.Countdown.Fusion
