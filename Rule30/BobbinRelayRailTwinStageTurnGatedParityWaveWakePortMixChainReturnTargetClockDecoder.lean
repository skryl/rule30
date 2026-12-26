import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChainReturnTargetClockSpace

/-!
All sixteen functions of the two current digits are present together at fixed physical sites.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return.Target.Binary.Countdown
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Decoder

def pin : Bool → Bool → Bool → Bool → Nat
  | false,false,false,false => 2
  | true,false,false,false => 30
  | false,true,false,false => 44
  | true,true,false,false => 38
  | false,false,true,false => 40
  | true,false,true,false => 5
  | false,true,true,false => 53
  | true,true,true,false => 41
  | false,false,false,true => 32
  | true,false,false,true => 29
  | false,true,false,true => 3
  | true,true,false,true => 74
  | false,false,true,true => 26
  | true,false,true,true => 31
  | false,true,true,true => 46
  | true,true,true,true => 0

def lane (f : Op) := pin (f false false) (f true false) (f false true) (f true true)

private theorem table : ∀u v a b c e,
    let r := scan (record u v) 100
    let i := pin a b c e
    let p := if u then if v then e else b else if v then c else a
    i<75 ∧ r.ones.testBit i=p ∧ r.zeros.testBit i=(!p) := by
  decide +kernel

def Outputs (x : Row) (o d : Int) (t : Nat) (u v : Bool) :=
  ∀f : Op,rail x o t (d+↑(lane f))=f u v

variable {x : Row} {o d : Int} {t k : Nat} {u v : Bool}

theorem decode (q : Fits x o d t 27 (record u v)) (p : Delivers x o d t clock 100) :
    Outputs x o d (t+100) u v := by
  intro f
  have h : lane f<75 ∧ (scan (record u v) 100).ones.testBit (lane f)=f u v ∧
      (scan (record u v) 100).zeros.testBit (lane f)=(!(f u v)) := by
    cases u <;> cases v <;>
      exact table _ _ (f false false) (f true false) (f false true) (f true true)
  have z := carried (extend q) p _ h.1
  rw [h.2.1,h.2.2] at z
  cases e : f u v
  · exact z.2 (by rw [e];rfl)
  exact z.1 e

theorem repeatedly (q : Fits x o d t 27 (record u v))
    (p : Delivers x o d t clock (5*k+100)) :
    ∃b w, number b w=(number u v+3*k)%4 ∧ Outputs x o d (t+100+5*k) b w := by
  obtain ⟨b,w,e,g⟩ := countdown (n:=k) q (fun i l => p i (by omega))
  have h : Delivers x o d (t+5*k) clock 100 := by
    intro i l
    rw [Nat.add_assoc,p _ (by omega),clock,clock,show (5*k+i)%5=i%5 by omega]
  rw [show t+100+5*k=t+5*k+100 by omega]
  exact ⟨b,w,e,decode g h⟩

theorem autonomousOutputs (f : Op) (w b : Bool) (y : Tape) (n k : Nat) :
    ∃u v,number u v=(number b (f b w)+3*k)%4 ∧
      Outputs (launch f w b y n) 0 0 (200+5*k) u v := by
  obtain ⟨_,_,g,z⟩ := launchExteriors f w b y n
  exact repeatedly (atHundred z g) (every z (5*k+100))

end Decoder

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return.Target.Binary.Countdown
