import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChainReturnTargetFusionLongWord

/-!
One 40-tick precharge cycle forces each active successor up to the next guard.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return.Target.Binary.Countdown.Fusion
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

set_option exponentiation.threshold 6000000
set_option maxHeartbeats 1000000000
set_option maxRecDepth 50000

namespace Long
namespace Spread

abbrev VerifiedWord := Long.VerifiedWord

variable {x : Row} {o d : Int} {t m w i k : Nat}

theorem basic (y : Row) (w : Nat) : Fits (model y w) 0 0 0 size (known w) := by
  intro i l
  simp only [known,rail,Rule30.run,model,Int.ofNat_zero,Int.sub_zero,Int.zero_add,
    if_neg (show ¬(↑i:Int)<0 by omega),show (↑i:Int).toNat=i by omega,
    Nat.testBit_xor,Nat.testBit_two_pow_sub_one,decide_eq_true l]
  cases w.testBit i <;> decide

theorem running (p : Delivers x o d t clock m) (w : Nat)
    (l : k≤m) (q : i<size) :
    accepts (Carrier.ray (model (zone x o d t) w) k i)
      ((Decoder.scan (known w) k).ones.testBit i)
      ((Decoder.scan (known w) k).zeros.testBit i) := by
  have r := Decoder.carried (r:=k) (basic (zone x o d t) w) (fun j h => flows p w j (by omega))
  have g := r i q
  rw [rail,Nat.zero_add,show (0:Int)-↑k+(0+↑i)=↑i-↑k by omega] at g
  exact g

theorem witness (p : Delivers x o d t clock 40) (l : k≤40) (r : i<size)
    (z : (lit w k).testBit i=true) :
    ∃j,j<k ∧ Carrier.ray (model (zone x o d t) w) j i=true := by
  induction k with
  | zero => simp [lit] at z
  | succ k ih =>
    rw [lit,Nat.testBit_or,Bool.or_eq_true] at z
    rcases z with z|z
    · obtain ⟨j,h,e⟩ := ih (by omega) z
      exact ⟨j,by omega,e⟩
    exact ⟨k,by omega,(running p w (by omega) r).1 z⟩

theorem returns (q : VerifiedWord w) (p : Delivers x o d t clock 40) (r : i<size) :
    Carrier.ray (model (zone x o d t) w) 40 i=w.testBit i := by
  obtain ⟨_,a,b,_⟩ := q
  have e := congrArg (fun n : Nat => n.testBit i) a
  have f := congrArg (fun n : Nat => n.testBit i) b
  simp only [Nat.testBit_mod_two_pow,Nat.testBit_two_pow_sub_one,decide_eq_true r,
    Bool.true_and,Nat.testBit_or] at e f
  have s := running p w (k:=40) (by omega) r
  rw [f] at e s
  cases g : w.testBit i
  · rw [g,Bool.false_or] at e
    exact s.2 e
  exact s.1 g

private theorem skip (a b : Nat) (p : 0<a) (q : 0<b) (r : b≠a) :
    decide (a-1=b-1)=false := by
  exact decide_eq_false (by omega)

theorem grow (g : VerifiedWord w) (q : Prefix x o d t m w)
    (p : Delivers x o d t clock 40) (r : width≤m) (s : m<size) (f : m≠guardBit) :
    Prefix x o d (t+40) (m+1) w := by
  have mr : 27≤m := Nat.le_trans (by decide : 27≤width) r
  let y := zone x o d t
  have a : Carrier.Agree (↑(m-1:Nat)) y (model y w) := by
    intro i l
    rw [model]
    split
    · rfl
    have b := zones x o d t 0 i
    rw [Transit.Wake.start,Nat.add_zero,show i=↑i.toNat by omega] at b
    rw [show i=↑i.toNat by omega,show (↑i.toNat:Int).toNat=i.toNat by omega]
    exact b.trans (q i.toNat (by omega))
  have b := g.2.2.2.2.2.2.2
  have h := congrArg (fun n : Nat => n.testBit (m-1)) b
  have gr : 0<guardBit := by decide
  simp only [Nat.testBit_mod_two_pow,Nat.testBit_or,Nat.testBit_two_pow_sub_one,
    Nat.testBit_two_pow,decide_eq_true (show m-1<size-1 by omega),Bool.true_and,
    decide_eq_false (show ¬m-1<width-1 by omega),Bool.or_false,
    skip guardBit m gr (by omega) f] at h
  obtain ⟨j,l,e⟩ := witness p (by decide) (by omega) h
  have z := EpochFork.spread a l e
  intro i t'
  rw [←zones]
  exact (z _ (by omega)).trans (returns g p (by omega))

end Spread
end Long

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return.Target.Binary.Countdown.Fusion
