import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChainReturnTargetClockSchedule

/-!
After an arbitrary finite number of rounds the low bit can return to permanent storage.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return.Target.Binary.Countdown
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

def span (n : Nat) := 95+5*(4*n+1)

def boot (y x : Row) (z o d : Int) (t U : Nat) (f : Op) (w : Bool) (n : Nat) :=
  restart (issue y z d t (feedAt f w) (span n)) x z o d (t+span n) U

variable {x y y' : Row} {z o d : Int} {t T U N n : Nat} {b : Bool}

theorem preserves (y x : Row) (z o d : Int) (t U : Nat) (f : Op) (w : Bool) (k : Nat) :
    Keeps (boot y x z o d t U f w k) y (intercept z d t) ∧
      Delivers (boot y x z o d t U f w k) z d t (feedAt f w) (span k) := by
  have p := issues y z d t (feedAt f w) (span k)
  have e : Keeps (boot y x z o d t U f w k) (issue y z d t (feedAt f w) (span k))
      (intercept z d (t+span k)) := untouched _ _ _ _
  refine ⟨p.1.comp e (by unfold intercept;omega),?_⟩
  intro i u
  exact (e.pair (by unfold intercept;omega)).trans (p.2 i u)

theorem stageCommon (a : Boundary y y' (intercept z d t) t)
    (p : ∀i<intercept z d t,y i=y' i) (x : Row) (o : Int) (U : Nat)
    (f : Op) (w : Bool) (k : Nat) :
    ∀i<intercept z d t,boot y x z o d t U f w k i=boot y' x z o d t U f w k i :=
  joinWest (covered a (feedAt f w) (span k)) (issueWest a p _ _) _

theorem operate (h : Drifted x o T) (q : Landing x o T n U)
    (a : block y (origin N) (address x o T n) t=home b)
    (p : U%4=t%4) (r : Fixed y t) (f : Op) (w : Bool) (k : Nat) :
    let d := (↑(address x o T n) : Int)
    let Y := boot y x (origin N) o d t U f w k
    let s := t+span k
    Active Y (origin N) d t b w f (4*k+1) ∧ Fixed Y s ∧
      Stored Y x (origin N+3) o s U T n (!b) ∧ Echo Y (origin N+3) d s (period n) (!b) := by
  intro d Y s
  have p0 := issues y (origin N) d t (feedAt f w) (span k)
  have e := closing ((p0.1.face (by unfold d;omega)).trans a) p0.2
  have u := returned h q (show U%4=s%4 by unfold s span;omega) e
  have v := preserves y x (origin N) o d t U f w k
  refine ⟨(scheduled ((v.1.face (by unfold d;omega)).trans a) v.2).1,⟨western u.1.1,?_⟩,u,replayed h q u⟩
  obtain ⟨j,l⟩ := r.2
  refine ⟨j+(intercept (origin N) d t).toNat,?_⟩
  intro i g
  exact (v.1 i (by omega)).trans (l i (by omega))

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return.Target.Binary.Countdown
