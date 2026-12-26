import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChainReturnTargetFusionStretch

/-!
After seeing the one additional guard the row matches one of two start phases, irrespective of the unknown bit just past that guard.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return.Target.Binary.Countdown.Fusion
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Long.Spread
variable {x : Row} {o d : Int} {t m w i k : Nat}

theorem prior (q : VerifiedWord w) (p : Delivers x o d t clock 40) (r : i<guardBit) :
    Carrier.ray (model (zone x o d t) w) 20 i=w.testBit i := by
  obtain ⟨_,_,_,a,b,_⟩ := q
  have e := congrArg (fun n : Nat => n.testBit i) a
  have f := congrArg (fun n : Nat => n.testBit i) b
  simp only [Nat.testBit_mod_two_pow,Nat.testBit_two_pow_sub_one,decide_eq_true r,
    decide_eq_true (show i<guardBit+1 by omega),Bool.true_and,Nat.testBit_or] at e f
  have s := running p w (k:=20) (by omega) (Nat.lt_trans r (by decide : guardBit<size))
  rw [f] at e s
  cases g : w.testBit i
  · rw [g,Bool.false_or] at e
    exact s.2 e
  exact s.1 g

theorem agrees (q : Prefix x o d t m w) (l : 0<m) :
    Carrier.Agree (↑(m-1:Nat)) (zone x o d t) (model (zone x o d t) w) := by
  intro i h
  rw [model]
  split
  · rfl
  have b := zones x o d t 0 i
  rw [Transit.Wake.start,Nat.add_zero,show i=↑i.toNat by omega] at b
  rw [show i=↑i.toNat by omega,show (↑i.toNat:Int).toNat=i.toNat by omega]
  exact b.trans (q i.toNat (by omega))

theorem align (g : VerifiedWord w) (q : Prefix x o d t guardBit w)
    (p : Delivers x o d t clock 40) :
    ∃r, 1≤r ∧ r≤2 ∧ Prefix x o d (t+20*r) (guardBit+1) w := by
  let z := zone x o d t
  let v := model z w
  have l : 0<guardBit := by decide
  have h : guardBit<size := by decide
  have a : Carrier.Agree (↑(guardBit-1:Nat)) (Carrier.ray z 20) (Carrier.ray v 20) :=
    (agrees q l).after 20
  have b : Carrier.ray v 20 (↑guardBit)=true :=
    (running p w (k:=20) (by decide) h).1 g.2.2.2.2.2.1
  cases f : Carrier.ray z 20 (↑guardBit)
  · refine ⟨1,by decide,by decide,?_⟩
    intro i e
    rw [←zones]
    by_cases k : i=guardBit
    · subst i
      exact f.trans g.2.2.2.2.2.2.1.symm
    exact (a _ (by omega)).trans (prior g p (by omega))
  have m : Carrier.Agree (↑guardBit) (Carrier.ray z 20) (Carrier.ray v 20) := by
    intro i e
    by_cases k : i=↑guardBit
    · subst i
      exact f.trans b.symm
    exact a i (by omega)
  have r := m.after 20
  rw [←Carrier.add,←Carrier.add] at r
  refine ⟨2,by decide,by decide,?_⟩
  intro i e
  rw [←zones]
  exact (r _ (by omega)).trans (returns g p (by omega))

end Long.Spread

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return.Target.Binary.Countdown.Fusion
