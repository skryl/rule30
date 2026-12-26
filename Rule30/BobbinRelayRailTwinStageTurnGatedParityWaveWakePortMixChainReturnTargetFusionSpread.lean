import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChainReturnTargetFusionIdeal

/-!
One more lane synchronizes on each twenty-tick return, independently of the unknown eastern suffix.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return.Target.Binary.Countdown.Fusion
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

set_option exponentiation.threshold 7000
variable {x : Row} {o d : Int} {t m w i k : Nat} {u v : Bool}

theorem witness (p : Delivers x o d t clock 20) (l : k≤20) (r : i<width)
    (z : (highs w k).testBit i=true) :
    ∃j,j<k ∧ Carrier.ray (model (zone x o d t) w) j i=true := by
  induction k with
  | zero => simp [highs] at z
  | succ k ih =>
    rw [highs,Nat.testBit_or,Bool.or_eq_true] at z
    rcases z with z|z
    · obtain ⟨j,h,e⟩ := ih (by omega) z
      exact ⟨j,by omega,e⟩
    exact ⟨k,by omega,(running p w (by omega) r).1 z⟩

theorem returns (p : Delivers x o d t clock 20) (r : i<width) :
    Carrier.ray (model (zone x o d t) (expanded u v)) 20 i=(expanded u v).testBit i := by
  obtain ⟨_,_,_,a,b,_⟩ := canonical u v
  have e := congrArg (fun n : Nat => n.testBit i) a
  have f := congrArg (fun n : Nat => n.testBit i) b
  simp only [Nat.testBit_mod_two_pow,Nat.testBit_two_pow_sub_one,decide_eq_true r,
    Bool.true_and,Nat.testBit_or] at e f
  have s := running p (expanded u v) (k:=20) (by omega) r
  rw [f] at e s
  cases g : (expanded u v).testBit i
  · rw [g,Bool.false_or] at e
    exact s.2 e
  exact s.1 g

theorem spread (q : Prefix x o d t m (expanded u v))
    (p : Delivers x o d t clock 20) (r : 27≤m) (s : m<width) :
    Prefix x o d (t+20) (m+1) (expanded u v) := by
  let y := zone x o d t
  let w := expanded u v
  have a : Carrier.Agree (↑(m-1:Nat)) y (model y w) := by
    intro i l
    rw [model]
    split
    · rfl
    have b := zones x o d t 0 i
    rw [Transit.Wake.start,Nat.add_zero,show i=↑i.toNat by omega] at b
    rw [show i=↑i.toNat by omega,show (↑i.toNat:Int).toNat=i.toNat by omega]
    exact b.trans (q i.toNat (by omega))
  obtain ⟨_,_,_,_,_,b⟩ := canonical u v
  have g := congrArg (fun n : Nat => n.testBit (m-1)) b
  simp only [Nat.testBit_mod_two_pow,Nat.testBit_or,Nat.testBit_two_pow_sub_one,
    decide_eq_true (show m-1<width-1 by omega),Bool.true_and,
    decide_eq_false (show ¬m-1<26 by omega),Bool.or_false] at g
  obtain ⟨j,l,e⟩ := witness p (by decide) (by omega) g
  have z := EpochFork.spread a l e
  intro i h
  rw [←zones]
  exact (z _ (by omega)).trans (returns p (by omega))

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return.Target.Binary.Countdown.Fusion
