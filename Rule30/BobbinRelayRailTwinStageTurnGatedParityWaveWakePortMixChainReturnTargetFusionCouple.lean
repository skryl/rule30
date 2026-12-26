import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChainReturnTargetFusionPrime

/-!
Both launches can use the same origin, absolute exteriors, reference date and arithmetic input.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return.Target.Binary.Countdown.Fusion
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

def epoch (t m : Nat) := t+onset m+44+156

def Choice (x y : Row) (o d : Int) (t : Nat) (c h : Bool) :=
  ∃e, Pulse (frame x o d t) 0 c h (!e) ∧ Pulse (frame y o d t) 0 c h e

variable {x y : Row} {o d : Int} {t k m : Nat} {u v c b : Bool} {f g h : Op}

theorem couple (a : Installed x o d t u v c b k m)
    (q : Installed y o d t u v c b k (m+3)) :
    Choice x y o d (epoch t (m+3)) c b := by
  obtain ⟨_,_,l,r,s,z⟩ := a
  obtain ⟨_,_,L,R,S,Z⟩ := q
  have p := frameEqual (feedEqual (matchPrefix l L) r R) s S
  obtain ⟨e,A,B⟩ := tilt p z Z
  refine ⟨e,?_,B⟩
  intro i
  rw [Nat.zero_add,show epoch t (m+3)=t+onset m+44+156+60 by unfold epoch onset;omega,
      later,←Carrier.add]
  exact A i

theorem placeInstalled (q : Installed x o d t u v c b k m) (s : Nat) :
    Installed (place x o d s) (o-biasAt o d s) d t u v c b k m := by
  unfold Installed Digits Decoder.Outputs wall Prefix Delivers wire
  simp only [placed,fixedFrame]
  exact q

theorem past (q : Installed x o d t u v c b k m) :
    wall x o d (t+onset (m+3)+44) := by
  rw [show t+onset (m+3)+44=t+onset m+44+3*20 by unfold onset;omega]
  exact sustained q.2.2.2.2.1 20

theorem east (q : Fixed x t) (e : Keeps y x (intercept o d t)) :
    ∃k : Nat,∀i : Int,↑k<i → y i=false := by
  obtain ⟨m,l⟩ := q.2
  refine ⟨m+(intercept o d t).toNat,?_⟩
  intro i b
  exact (e i (by omega)).trans (l _ (by omega))

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return.Target.Binary.Countdown.Fusion
