import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChainReturnTargetReport

/-!
The same incoming instructions reach the nine-lane strip on the launch with the permanent tap.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return.Target
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

variable {x : Row} {o : Int} {T n N u : Nat}

theorem supplied (h : Drifted x o T) (l : 1≤N) (g : pause N n (address x o T n)≤u)
    (r U : Nat) (c : Bool) (w : Tape) (b : Bool) (f : Plan) (m : Nat) :
    ∃v,Delivers (executeAt x o T n N r u U c w b f m)
      (origin N) (address x o T n) (date N r+u) (code v f) (length m) := by
  let s := date N r+u
  let d := (↑(address x o T n) : Int)
  let y := input x o T n N r w false c
  let v := rail y (origin N) s (d-4)
  have q := Chain.uniform (share h l g r c w b false) (Nat.le_add_right _ _)
    (code v (pad f m)) (length (total s m U))
  refine ⟨v,?_⟩
  intro i a
  have e := (bound s m U).1
  have z : i<length (total s m U) := by unfold length at *;omega
  have j : date N r+u+i<endAt s m U := by unfold endAt s at *;omega
  rw [executeAt,samePairs j]
  exact (q i z).trans (unpad f m v a)

theorem delivered (h : Drifted x o T) (l : 1≤N) (g : pause N n (address x o T n)≤u)
    (r U : Nat) (c : Bool) (a b : Tape) (f : Plan) (m : Nat) (j v : Bool) :
    ∃z,Delivers (machine x o T n N r u U c a b f m j v) (origin N)
      (address x o T n) (date N r+u) (code z f) (length m) :=
  supplied h l g r U c (if v then b else a) (bias x o T n N r u b ^^ j) f m

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return.Target
