import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChainSchedule

/-!
A common western zone up to the mixing event, for every command plan.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

/-- Both alternatives of the debit have the same initial responses
west of lane d. The light cone also agrees below contact. -/
def Zone (X : Seeds) (o d : Int) (t s : Nat) :=
  ∀v,Shared (X false v) (X true v) o d t (intercept o d s)

variable {x : Row} {o : Int} {T n N r u : Nat}

theorem keepZone {y y' z : Row} {d : Int} {t s : Nat}
    (h : Shared y z o d t (intercept o d s)) (g : Shared y' z o d t (intercept o d s))
    (f : Plan) (m : Nat) :
    Shared (driver y z o d s f m) (driver y' z o d s f m) o d t (intercept o d s) := by
  refine ⟨fun i l => (agreement h f m i l).trans (agreement g f m i l).symm,?_⟩
  intro q l
  exact (background h f m q l).trans (background g f m q l).symm

theorem zone (h : Drifted x o T) (l : 1≤N) (g : pause N n (address x o T n)≤u)
    (r : Nat) (c : Bool) (a b : Tape) (f : Plan) (m : Nat) :
    Zone (rows x o T n N r u c a b f m) (origin N)
      (address x o T n) (date N r) (date N r+u) := by
  intro v
  let V := if v then b else a
  let j := bias x o T n N r u b
  exact keepZone (share h l g r c V (j ^^ false) false)
    (share h l g r c V (j ^^ true) false) f m

theorem penultimate (h : Drifted x o T) (l : 1≤N) (g : pause N n (address x o T n)≤u)
    (r : Nat) (c : Bool) (a b : Tape) (f : Plan) (m : Nat) (j v : Bool) :
    rail (rows x o T n N r u c a b f m j v) (origin N)
      (date N r+u+4) (↑(address x o T n)+1)=true :=
  (stage h l g r c (if v then b else a) (bias x o T n N r u b ^^ j) f m).2.2.2.2.2.1

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain
