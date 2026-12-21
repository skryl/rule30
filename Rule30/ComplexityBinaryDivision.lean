import Rule30.ComplexityBinaryRow

/-!
Whole-row tables, low bit first. Serial division at an input pin
takes one carry in {0,...,4792}. The same calculation recovers
the correct field residue on every other address.
-/
namespace Rule30.Complexity.Packed.Binary
open ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel.Field.Pair.Prime
open Balanced (Op act exec)
open Balanced.Op
open Actions (Cell)
open Positive (Pin Plan load)
open Rotor.Cap (detector)
set_option maxHeartbeats 4600000
set_option maxRecDepth 9200
set_option Elab.async false
variable {α : Type} {b : Bool} {m : Nat}

namespace Patch.Serial
variable {c x i u : Nat}

/-- Output bit given the current carry and incoming bit. -/
def digit (c b : Nat) := (c+b)%2

def next (c b : Nat) := (c+4793*digit c b)/2

theorem feed (c : Nat) {b : Nat} (l : b<2) :
    c+4793*digit c b=b+2*next c b := by
  unfold next digit
  omega

theorem bound {b : Nat} (h : c<4793) : next c b<4793 := by
  unfold next digit
  omega

/-- Process the first m low bits of x. Return the emitted digits
as a number and the final carry. Division of the unprocessed input
by two just moves its next digit to the low position. -/
def series : Nat → Nat → Nat → Nat × Nat
  | 0,c,_ => (0,c)
  | m+1,c,x =>
    let rest := series m (next c (x%2)) (x/2)
    (digit c (x%2)+2*rest.1,rest.2)

theorem size (m x : Nat) (h : c<4793) :
    (series m c x).1<2^m ∧ (series m c x).2<4793 := by
  induction m generalizing c x with
  | zero => exact ⟨Nat.zero_lt_one,h⟩
  | succ m ih =>
    have a := ih (x/2) (bound (b:=x%2) h)
    rw [series,Nat.pow_succ]
    dsimp only
    unfold digit
    exact ⟨by omega,a.2⟩

theorem correct (m x c : Nat) :
    c+4793*(series m c x).1+2^m*(x/2^m)=x+2^m*(series m c x).2 := by
  induction m generalizing c x with
  | zero => simp [series,Nat.add_comm]
  | succ m ih =>
    have t := ih (x/2) (next c (x%2))
    have h := feed c (show x%2<2 by omega)
    rw [series,Nat.pow_succ,show x/(2^m*2)=x/2/2^m by rw [Nat.div_div_eq_div_mul,Nat.mul_comm]]
    dsimp only
    rw [Nat.mul_right_comm (2^m) 2,Nat.mul_right_comm (2^m) 2]
    omega

theorem serial (m c : Nat) (h : i<2^m) :
    (series m c (c+4793*i)).1=i := by
  induction m generalizing c i with
  | zero => simp only [Nat.pow_zero] at h;rw [show i=0 by omega];rfl
  | succ m ih =>
    rw [Nat.pow_succ] at h
    rw [series]
    dsimp only
    have e : digit c ((c+4793*i)%2)=i%2 := by unfold digit;omega
    have f : (c+4793*i)/2=next c ((c+4793*i)%2)+4793*(i/2) := by
      unfold next
      rw [e]
      omega
    rw [f,e,ih _ (show i/2<2^m by omega)]
    omega

theorem atPin (h : i<2^m) :
    (series m 3295 ((6591+9586*i)/2)).1=i := by
  rw [show (6591+9586*i)/2=3295+4793*i by omega,serial m _ h]

def residue (m a hi c : Nat) : Nat :=
  Int.toNat (((6590 : Int)+↑a+2*(↑(2^m:Nat)*↑hi-↑(2^m:Nat)*↑c))%9586)

theorem field (m j : Nat) :
    residue m (j%2) (j/2/2^m) (series m 3295 (j/2)).2=j%9586 := by
  have t := correct m (j/2) 3295
  unfold residue
  rw [←Int.natCast_mul,←Int.natCast_mul]
  omega

theorem highBits (h : x<2^(m+15)) : x/2/2^m<16384 := by
  rw [Nat.pow_add,show 2^15=32768 by decide] at h
  rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos m),Nat.mul_comm]
  omega

end Patch.Serial
end Rule30.Complexity.Packed.Binary
