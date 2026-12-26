import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChainReturnTargetFusionBatch

/-!
Reduce all the two-output certificates to masked numerical equalities checked by the kernel.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return.Target.Binary.Countdown.Fusion
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Packed

def first (j : Nat) := j.testBit 1
def second (j : Nat) := j.testBit 0

def initial (n : Nat) : Mask :=
  ⟨pack (fun j => (front (first j) (second j)).ones) n,
   pack (fun j => (front (first j) (second j)).zeros) n⟩

def evaluate (n : Nat) (p : Nat → Nat) :=
  steps n (steps n (initial n) (codes n p) 44) (ticks n) 156

def target (f g : Nat → Bool) (j : Nat) := EpochFork.state (f j) (g j) >>> 6

def Good (n : Nat) (z : Mask) (f g : Nat → Bool) :=
  (z.ones ||| z.zeros)=pack (fun _ => 2^116-1) n ∧ z.ones=pack (target f g) n

variable {n j : Nat} {p : Nat → Nat} {f g : Nat → Bool} {x y : Mask}

theorem observe (h : j<n) (p : Nat → Nat) :
    View j (evaluate n p) (arrive (first j) (second j) (p j) 44) := by
  have z : View j (initial n) (front (first j) (second j)) :=
    ⟨fun _ l => bit h l _,fun _ l => bit h l _⟩
  have e := steps_ok h z (codes_ok h p)
  have a := steps_ok (k:=156) h e (fun i _ => ticks_ok h i)
  unfold arrive
  rw [front_ok]
  exact a

theorem matchTarget (h : j<n) (z : View j x y) (r : Good n x f g) :
    Verified y (f j) (g j) := by
  constructor
  · apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_mod_two_pow,Nat.testBit_two_pow_sub_one]
    by_cases l : i<116
    · have e := bit h l (fun _ => 2^116-1)
      rw [←r.1,Nat.testBit_or,z.1 _ l,z.2 _ l,Nat.testBit_two_pow_sub_one] at e
      rw [Nat.testBit_or,e,Bool.and_self]
    rw [decide_eq_false l,Bool.false_and]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow]
  by_cases l : i<116
  · have e := bit h l (target f g)
    rw [←r.2,z.1 _ l] at e
    rw [decide_eq_true l,Bool.true_and,e]
    rfl
  have u : EpochFork.state (f j) (g j) >>> 6 < 2^116 := by
    cases f j <;> cases g j <;> decide
  rw [decide_eq_false l,Bool.false_and,
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le u (Nat.pow_le_pow_right (by decide) (by omega)))]

theorem inspect (h : j<n) (r : Good n (evaluate n p) f g) :
    Verified (arrive (first j) (second j) (p j) 44) (f j) (g j) :=
  matchTarget h (observe h p) r

end Packed

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return.Target.Binary.Countdown.Fusion
