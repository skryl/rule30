import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChainReturnTargetFusionHigher

/-!
An autonomous zero-controlled update at a fixed higher address and a subsequent write consuming its result.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return.Target.Binary.Countdown.Fusion
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

def isZero : Op := fun a b => !(a || b)

def ZeroStep (y : Row) (z e : Bool) :=
  y 65=true ∧ y 115=z ∧ y 6183=z ∧ y 6184=false ∧ y 6185=e ∧
    Act (Carrier.ray y 1) 6185 (e ^^ z)

def ZeroRun (x : Row) (o d : Int) (t : Nat) (u v : Bool) :=
  let z := rail x o (t+195) (d+30)
  z=isZero u v ∧
  ∃e,∀k,ZeroStep (frame x o d (t+395+(EpochFork.Bank.delay+12*k))) z (EpochFork.value e k)

variable {x : Row} {o d : Int} {t k : Nat} {u v c h e : Bool}

theorem zeroStep (q : Step x true h e) : ZeroStep x h e := by
  obtain ⟨y,a,b⟩ := q
  obtain ⟨_,g,r⟩ := y.positions
  have i := y.data
  have j := y.writes
  rw [g,r] at i
  rw [r] at j
  rw [Bool.true_and] at a b
  exact ⟨y.same.1,i.1,a,j.1,i.2,b⟩

theorem repeats (q : Station x o d t u v c h 44) :
    ∃e,∀k,Step (frame x o d (t+395+(EpochFork.Bank.delay+12*k))) c h (EpochFork.value e k) := by
  obtain ⟨e,z⟩ := alternate (higher q.2.1.2.2.2)
  refine ⟨e,?_⟩
  intro k
  rw [later]
  exact z k

theorem zeroRun (q : Station x o d t u v true (isZero u v) 44) :
    ZeroRun x o d t u v := by
  have p : rail x o (t+195) (d+30)=isZero u v := q.2.1.2.1 isZero
  obtain ⟨e,z⟩ := repeats q
  refine ⟨p,e,?_⟩
  intro k
  rw [p]
  exact zeroStep (z k)

theorem programs {T n N r u U : Nat} {a b : Tape} {f : Op} {w : Bool} {Y : Seeds}
    (q : Board Y x o T n N r u U a b f w 44 (fun _ _ => true) isZero)
    (j v : Bool) :
    let d := (↑(address x o T n) : Int)
    let t := endAt (date N r+u) 0 U
    let z := origin N - biasAt (origin N) d (t+195+44)
    ZeroRun (Y j v) z d t (j && v) (f (j && v) w) :=
  zeroRun (q.1 j v).2.2

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return.Target.Binary.Countdown.Fusion
