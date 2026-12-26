import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChainReturnTargetClockWide

/-!
An intrinsic zero flag is the actual west input of the next high-bit write.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return.Target.Binary.Countdown
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

def known (a : Mask) (i : Nat) (p : Bool) :=
  a.ones.testBit i=p ∧ a.zeros.testBit i=(!p)

private theorem lookup : ∀u v,
    let a := driftWide (record u v) 20
    (a.ones.testBit 3=u ∧ a.zeros.testBit 3=(!u)) ∧
    (a.ones.testBit 26=v ∧ a.zeros.testBit 26=(!v)) ∧
    (a.ones.testBit 30=(!(u || v)) ∧ a.zeros.testBit 30=(!(!(u || v)))) ∧
    (a.ones.testBit 31=(!u || v) ∧ a.zeros.testBit 31=(!(!u || v))) ∧
    (a.ones.testBit 32=(u && v) ∧ a.zeros.testBit 32=(!(u && v))) := by
  decide +kernel

def ZeroPort (x : Row) (o d : Int) (t : Nat) (b h : Bool) :=
  Digits x o d t b h ∧
    rail x o t (d+30)=(!(b || h)) ∧
    rail x o t (d+31)=(!b || h) ∧ rail x o t (d+32)=(b && h) ∧
    rail x o (t+1) (d+32)=h

variable {x : Row} {o d : Int} {t i : Nat} {a : Mask} {b h : Bool}

private theorem valueAt (q : Fits x o d t 33 a) (p : i<33) (e : known a i b) :
    rail x o t (d+↑i)=b := by
  have z := q i p
  rw [e.1,e.2] at z
  cases b
  · exact z.2 rfl
  exact z.1 rfl

theorem port (q : Fits x o d t 27 (record b h)) (p : Delivers x o d t clock 20) :
    ZeroPort x o d (t+20) b h := by
  have z := carried (enlarge q) p
  obtain ⟨r,s,v,g,k⟩ := lookup b h
  have l := valueAt z (i:=30) (by decide) (b:=(!(b || h))) v
  have m := valueAt z (i:=31) (by decide) (b:=(!b || h)) g
  have w := valueAt z (i:=32) (by decide) (b:=(b && h)) k
  refine ⟨⟨valueAt z (i:=3) (by decide) r,valueAt z (i:=26) (by decide) s⟩,l,m,w,?_⟩
  have e := tick x o (t+20) (d+30)
  rw [show d+30+1=d+↑(31:Nat) by omega,show d+30+2=d+↑(32:Nat) by omega] at e
  exact e.trans (by
    rw [show d+30=d+↑(30:Nat) by omega,l,m,w]
    cases b <;> cases h <;> rfl)

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return.Target.Binary.Countdown
