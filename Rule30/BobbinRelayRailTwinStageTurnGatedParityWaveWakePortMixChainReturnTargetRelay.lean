import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChainReturnTargetAngle

/-!
One compiled slot writes the target and moves that exact result to a usable next input.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return.Target
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

def relay (x : Row) (o d : Int) (t : Nat) (w : Bool) :=
  diagonal (stage x o d t w) o d (t+21)

def Step (x : Row) (o d : Int) (t : Nat) (b w : Bool) :=
  block x o d t=home b ∧
  Delivers x o d t (arm w) 21 ∧
  cells x o d (t+21)=loaded b w ∧
  Edge x o d (t+21) ∧
  rail x o (t+22) (d+8)=(b ^^ w) ∧
  block x (o+7) d (t+27)=home (b ^^ w)

variable {x y : Row} {o d : Int} {t : Nat} {b c w : Bool}

theorem stepOf (h : block x o d t=home b) (a : Delivers x o d t (arm w) 21)
    (q : Edge x o d (t+21)) : Step x o d t b w := by
  have e := loadNow a h
  exact ⟨h,a,e,q,(write e).2.2.2.2,(transfer q e).2⟩

theorem Step.next (a : Step x o d t b w) :
    block x (o+7) d (t+27)=home (b ^^ w) := a.2.2.2.2.2

theorem Step.path (a : Step x o d t b w) :
    Path x o d (t+21) := (transfer a.2.2.2.1 a.2.2.1).1

theorem Step.remains (a : Step x o d t b w)
    (p : Keeps y x (intercept (o+7) d (t+27))) : Step y o d t b w := by
  refine stepOf ((p.face (by unfold intercept;omega)).trans a.1) ?_ ?_
  · intro i l
    exact (p.pair (by unfold intercept;omega)).trans (a.2.1 i l)
  unfold Edge Saw
  repeat rw [p.lane (by unfold intercept;omega)]
  exact a.2.2.2.1

theorem runRelay (h : block x o d t=home b) (w : Bool) :
    Keeps (relay x o d t w) x (intercept o d t) ∧ Step (relay x o d t w) o d t b w := by
  have p := issues x o d t (arm w) 21
  have e := slant (stage x o d t w) o d (t+21)
  have u : Keeps (relay x o d t w) x (intercept o d t) :=
    p.1.comp e.1 (by unfold intercept;omega)
  refine ⟨u,stepOf ((u.face (by omega)).trans h) ?_ e.2⟩
  intro i l
  exact (e.1.pair (by unfold intercept;omega)).trans (p.2 i l)

theorem paired (h : block x o d t=home b) (g : block y o d t=home c)
    (a : Boundary x y (intercept o d t) t) (w : Bool) :
    Boundary (relay x o d t w) (relay y o d t w) (intercept (o+7) d (t+27)) (t+27) :=
  angled (covered a (arm w) 21) (runRelay h w).2.path (runRelay g w).2.path

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return.Target
