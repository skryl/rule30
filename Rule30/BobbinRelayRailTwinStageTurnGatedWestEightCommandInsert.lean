import Rule30.BobbinRelayRailTwinStageTurnGatedWestEightCommandCharts

/-!
The inverse rule extends each prescribed seventeen-cell header into a complete western profile.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight.Command
open Plan.Packed
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

/-- Leftmost disagreement follows the rightmost ray of influence. -/
theorem toggle (v t : Nat) : evolve (v ^^^ 1) t=evolve v t ^^^ 1 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [evolve,evolve,ih,update,update,Nat.shiftRight_xor_distrib,
      Nat.shiftRight_xor_distrib,show (1:Nat) >>> 1=0 from rfl,
      show (1:Nat) >>> (2*1)=0 from rfl,Nat.xor_zero,Nat.xor_zero,
      Nat.xor_assoc,Nat.xor_comm 1,←Nat.xor_assoc]

def insert (v : Nat) (z : Bool) :=
  let u := v <<< 1
  u ^^^ (z ^^ (evolve u 8).testBit 0).toNat

theorem computed (v : Nat) (z : Bool) :
    (evolve (insert v z) 8).testBit 0=z := by
  unfold insert
  cases z <;> cases e : (evolve (v <<< 1) 8).testBit 0 <;>
    simp [e,toggle,Nat.testBit_xor] <;> simpa using e

theorem inserted (v i : Nat) (z : Bool) : (insert v z).testBit (i+1)=v.testBit i := by
  let b := z ^^ (evolve (v <<< 1) 8).testBit 0
  change ((v <<< 1) ^^^ b.toNat).testBit (i+1)=_
  have a : b.toNat<2^(i+1) := by
    have q : i+1<2^(i+1) := Nat.lt_two_pow_self
    cases b <;> simp only [Bool.toNat_false,Bool.toNat_true] <;> omega
  rw [Nat.testBit_xor,Nat.testBit_lt_two_pow a,Nat.testBit_shiftLeft]
  simp

def trail (w : Nat) (p : Nat → Bool) : Nat → Nat
  | 0 => w
  | k+1 => insert (trail w p k) (p (k+8))

def pull (w : Nat) (p : Nat → Bool) (i : Nat) :=
  if i<17 then w.testBit (16-i) else (trail w p (i-16)).testBit 0

theorem trailBit (w : Nat) (p : Nat → Bool) (k i : Nat) (a : i≤k+16) :
    (trail w p k).testBit i=pull w p (k+16-i) := by
  induction k generalizing i with
  | zero => rw [trail,pull,if_pos (by omega),show 16-(0+16-i)=i by omega]
  | succ k ih =>
    cases i with
    | zero =>
      rw [pull,if_neg (by omega),show k+1+16-0-16=k+1 by omega]
    | succ i =>
      rw [trail,inserted,ih i (by omega),show k+1+16-(i+1)=k+16-i by omega]

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight.Command
