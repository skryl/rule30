import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChainReturnTargetFusionBorrow
import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChainReturnTargetFusionSelect

/-!
The arithmetic input chooses the instruction, the protected locations and the two possible routes to the fourth register. No commands are supplied after startup.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return.Target.Binary.Countdown.Fusion
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Fourth

def start (t m : Nat) := instant t m+(gap+48)

def Runs (y : Row) (o a : Int) (t m : Nat) (u d e : Bool) :=
  ∀n : Nat, let (b,g) := EpochFork.Bank.count d e n
    let x := frame y o a (start t m+6*n)
    Joint x u b g ∧ Advance x u b g ∧
      EpochFork.Registers.slot x 3=↑(address u) ∧
      wordAt x u=(wordAt (frame y o a (start t m)) u+7*n)%8

variable {x : Row} {Y : Bool → Row} {o a : Int} {t m k : Nat} {u v c d e : Bool}

private theorem trajectory (a : Nat → Nat) (p : a 0<8)
    (step : ∀n,a (n+1)=(a n+7)%8) (n : Nat) : a n=(a 0+7*n)%8 := by
  induction n with
  | zero => simpa only [Nat.mul_zero,Nat.add_zero] using (Nat.mod_eq_of_lt p).symm
  | succ n ih => rw [step n,ih,Nat.mod_add_mod,Nat.mul_succ 7,←Nat.add_assoc]

private theorem small (x : Row) (c : Bool) : wordAt x c < 8 := by
  have l : ∀d e f : Bool,encoded d e f<8 := by decide
  exact l _ _ _

theorem decreasing (p : EpochFork.Holds x EpochFork.Bank.width (EpochFork.Bank.word c d e))
    (n : Nat) :
    wordAt (Carrier.ray x (gap+48+6*n)) c=(wordAt (Carrier.ray x (gap+48)) c+7*n)%8 := by
  refine trajectory (fun i => wordAt (Carrier.ray x (gap+48+6*i)) c) (small _ _) ?_ n
  intro i
  dsimp only
  have z := (advance (every p i)).2.2.2.2.2.2.2.2
  rw [←Carrier.add] at z
  rw [Nat.mul_succ,←Nat.add_assoc (gap+48)]
  exact z

theorem runs (q : Dual Y o a t u v c d k m) (r : Reaches k u v c d e) (i : Bool) :
    Runs (Y i) o a t m c d ((!e) ^^ i) := by
  have p := placedBank q r i
  intro n
  simp only [start,Nat.add_assoc (instant t m),later (Y i) o a (instant t m)]
  have h := every p n
  exact ⟨h,advance h,location h,decreasing p n⟩

theorem independent (q : Dual Y o a t u v u v (Menu.code 0) m) (i : Bool) :
    Runs (Y i) o a t m u v (!i) := by
  simpa only [Bool.not_false,Bool.true_xor] using runs q (Menu.cleared u v) i

theorem programmed {f : Op} (q : Dual Y o a t u v u v (Menu.program f) m) :
    Evaluates Y o a t m u v f ∧
    ∀i, Runs (Y i) o a t m u v ((!(f u v ^^ (u && v))) ^^ i) :=
  ⟨computes q,runs q (Menu.selected f u v)⟩

end Fourth

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return.Target.Binary.Countdown.Fusion
