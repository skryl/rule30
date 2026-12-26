import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChainReturnTargetBinaryMove

/-!
One physical gate step with selector, new operand and the literal XOR write in the same launch.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return.Target.Binary
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

structure Command where
  fn : Op
  arg : Bool

def relay (x : Row) (o d : Int) (t : Nat) (c : Command) :=
  panel (issue x o d t (loadFeed c.arg) 10) o d (t+10) c.fn

def Step (x : Row) (o d : Int) (t : Nat) (b : Bool) (c : Command) :=
  block x o d t=home b ∧
  Delivers x o d t (loadFeed c.arg) 10 ∧
  cells x o d (t+10)=loaded b c.arg ∧
  Selects x o d (t+10) c.fn ∧
  rail x o (t+11) (d+8)=(b ^^ c.arg) ∧
  block x (o+7) d (t+20)=home (c.fn b c.arg)

variable {x y : Row} {o d : Int} {t : Nat} {b v : Bool} {c : Command}

theorem stepOf (h : block x o d t=home b) (a : Delivers x o d t (loadFeed c.arg) 10)
    (q : Selects x o d (t+10) c.fn) : Step x o d t b c := by
  have e := ready h a
  exact ⟨h,a,e,q,(write e).2.2.2.2,(transfer q e).2⟩

theorem Step.next (a : Step x o d t b c) :
    block x (o+7) d (t+20)=home (c.fn b c.arg) := a.2.2.2.2.2

theorem Step.watch (a : Step x o d t b c) :
    monitor x (intercept (o+7) d (t+20)) (t+11) 9=reference c.fn :=
  (transfer a.2.2.2.1 a.2.2.1).1

theorem Step.remains (a : Step x o d t b c)
    (p : Keeps y x (intercept (o+7) d (t+20))) : Step y o d t b c := by
  refine stepOf ((p.face (by unfold intercept;omega)).trans a.1) ?_ ?_
  · intro i l
    exact (p.pair (by unfold intercept;omega)).trans (a.2.1 i l)
  exact (retainStrip p (by unfold intercept;omega)).trans a.2.2.2.1

theorem runRelay (h : block x o d t=home b) (c : Command) :
    Keeps (relay x o d t c) x (intercept o d t) ∧ Step (relay x o d t c) o d t b c := by
  have p := issues x o d t (loadFeed c.arg) 10
  have e := configured (issue x o d t (loadFeed c.arg) 10) o d (t+10) c.fn
  have u : Keeps (relay x o d t c) x (intercept o d t) :=
    p.1.comp e.1 (by unfold intercept;omega)
  refine ⟨u,stepOf ((u.face (by omega)).trans h) ?_ e.2⟩
  intro i l
  exact (e.1.pair (by unfold intercept;omega)).trans (p.2 i l)

theorem paired (h : block x o d t=home b) (g : block y o d t=home v)
    (a : Boundary x y (intercept o d t) t) (c : Command) :
    Boundary (relay x o d t c) (relay y o d t c) (intercept (o+7) d (t+20)) (t+20) := by
  have z := (runRelay h c).2.watch.trans (runRelay g c).2.watch.symm
  apply extendBoundary _ z
  exact cover (covered a (loadFeed c.arg) 10) _ (by unfold intercept;omega)

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return.Target.Binary
