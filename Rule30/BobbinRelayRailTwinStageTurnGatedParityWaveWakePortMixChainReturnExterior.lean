import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChainReturnResume

/-!
Fixed absolute periodic tails and preservation of all earlier wire commands.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

variable {x y : Row} {N t : Nat}

theorem western (h : Drifted x (origin N+3) t) :
    ∀q≥48*t,x (-908-↑q)=band 0 (q+23) := by
  intro q l
  have b := retreat (j:=0) (x:=x) (o:=origin N+3)
    (t:=t) (fun i _ => congrFun h.1 i) (q+2*release N+3) (by omega)
  rw [show origin N+3-↑(q+2*release N+3 : Nat)= -908-↑q by unfold origin;omega] at b
  rw [b]
  apply rotation
  unfold release Bank.start Wave.base Recovery.bias
  omega

theorem eastern {o z d : Int} {U s k : Nat} (l : s≤t)
    (g : intercept z d s≤0)
    (a : ∀q : Int,↑k<q → y q=false) :
    ∀q : Int,↑k<q → restart y x z o d t U q=false := by
  intro i u
  exact (untouched _ _ _ _ _ (by unfold intercept at *;omega)).trans (a _ u)

theorem unchanged {o z d : Int} {U s k : Nat} (l : s≤t)
    (g : d≤2*(↑s-↑k)) (i : Nat) (e : i≤k) (a : Int) (v : 0≤a) :
    rail (restart y x z o d t U) z i a=rail y z i a :=
  keep _ _ _ _ _ _ _ _ _ (by omega)

theorem samePairs {o z d : Int} {U i : Nat} (l : i<t) :
    wire (restart y x z o d t U) z d i=wire y z d i := by
  rw [wire,wire,keep _ _ _ _ _ _ _ _ _ (by omega),keep _ _ _ _ _ _ _ _ _ (by omega)]

theorem sameOperands {o z d : Int} {U s : Nat} (l : s+2≤t) :
    rail (restart y x z o d t U) z s (d-4)=rail y z s (d-4) ∧
      rail (restart y x z o d t U) z s d=rail y z s d :=
  ⟨keep _ _ _ _ _ _ _ _ _ (by omega),keep _ _ _ _ _ _ _ _ _ (by omega)⟩

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return
