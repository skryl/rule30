import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChainReturnTargetFusionBit

/-!
A fixed-width arithmetic model for the actual prefix behind the two command rays. Each step consumes exactly one incoming pair.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return.Target.Binary.Countdown.Fusion
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

set_option exponentiation.threshold 7500

def lane (x z : Nat) :=
  let p := (x <<< 2) ||| z
  (p ^^^ ((p >>> 1) ||| x)) % 2^6180

def pattern (x code : Nat) : Nat → Nat
  | 0 => x
  | i+1 => lane (pattern x code i) ((code >>> (2*i))%4)

def trio (x : Nat) := lane (lane (lane x 3) 0) 2

def cycleN (x : Nat) : Nat → Nat
  | 0 => x
  | i+1 => trio (cycleN x i)

variable {x : Row} {o d : Int} {t n k a z : Nat}

private theorem inlet (q : Prefix x o d t width a) (l : z<4)
    (p : wire x o d t=(z.testBit 0,z.testBit 1)) (i : Nat) (r : i<width+2) :
    rail x o t (d-2+↑i)=((a <<< 2) ||| z).testBit i := by
  rw [Nat.testBit_or,Nat.testBit_shiftLeft]
  match i with
  | 0 =>
    rw [show d-2+↑(0:Nat)=d-2 by omega,decide_eq_false (by decide),Bool.false_and,Bool.false_or]
    exact congrArg Prod.fst p
  | 1 =>
    rw [show d-2+↑(1:Nat)=d-1 by omega,decide_eq_false (by decide),Bool.false_and,Bool.false_or]
    exact congrArg Prod.snd p
  | j+2 =>
    have b : z.testBit (j+2)=false := Nat.testBit_lt_two_pow
      (Nat.lt_of_lt_of_le (show z<2^2 from l) (Nat.pow_le_pow_right (by decide) (by omega)))
    rw [decide_eq_true (by omega),Bool.true_and,b,Bool.or_false,Nat.add_sub_cancel,
      show d-2+↑(j+2:Nat)=d+↑j by omega,q _ (by omega)]

theorem laneSound (q : Prefix x o d t width a) (l : z<4)
    (p : wire x o d t=(z.testBit 0,z.testBit 1)) :
    Prefix x o d (t+1) width (lane a z) := by
  intro i r
  have e := tick x o t (d-2+↑i)
  rw [show d-2+↑i+2=d+↑i by omega,show d-2+↑i+1=d-2+↑(1+i:Nat) by omega,
    inlet q l p _ (by omega),inlet q l p _ (by omega),q i r] at e
  rw [e,lane,Nat.testBit_mod_two_pow,decide_eq_true (show i<6180 from r),Bool.true_and]
  simp only [Nat.testBit_xor,Nat.testBit_or,Nat.testBit_shiftRight]

theorem patternSound (q : Prefix x o d t width a)
    (p : Delivers x o d t (translate k) n) :
    Prefix x o d (t+n) width (pattern a k n) := by
  induction n with
  | zero => exact q
  | succ i ih =>
    rw [pattern]
    apply laneSound (ih (fun j l => p j (by omega))) (Nat.mod_lt _ (by decide))
    rw [p i (by omega),translate,show (4:Nat)=2^2 by decide,
      Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow,
      Nat.testBit_shiftRight,Nat.testBit_shiftRight]
    simp

theorem oneTrio (q : Prefix x o d t width a) (p : wall x o d t) :
    Prefix x o d (t+3) width (trio a) := by
  have u := laneSound (z:=3) q (by decide) (triplet p 0 (by decide))
  have v := laneSound (z:=0) u (by decide) (triplet p 1 (by decide))
  exact laneSound (z:=2) v (by decide) (triplet p 2 (by decide))

theorem cycleSound (q : Prefix x o d t width a) (p : wall x o d t) (n : Nat) :
    Prefix x o d (t+3*n) width (cycleN a n) := by
  induction n with
  | zero => exact q
  | succ i ih =>
    rw [Nat.mul_succ,←Nat.add_assoc,cycleN]
    exact oneTrio ih (sustained p i)

theorem cycleAdd (a m n : Nat) : cycleN a (m+n)=cycleN (cycleN a m) n := by
  induction n with
  | zero => rfl
  | succ i ih => rw [←Nat.add_assoc,cycleN,cycleN,ih]

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return.Target.Binary.Countdown.Fusion
