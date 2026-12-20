import Rule30.SelectorWeightedPhysical

/-!
Unsigned binary addressing from single, uncomplemented sites. All
assignments reach the same physical interface simultaneously. The
width is linear in the maximum count and in the number of inputs.
-/
namespace Rule30.Selector.Weighted
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field Field.Write
open TwentyThree.ArrayBit.Parallel.Ripple (history)
set_option maxHeartbeats 2000000
set_option maxRecDepth 9000
set_option Elab.async false
set_option exponentiation.threshold 2048

variable {x y s a : Tape} {n i j k m u r : Nat} {b c d : Bool} {w : List Nat}
open Grid.Revisit.Visit
open Grid.Revisit.Visit.Quad.Pulse.Beat.Toggle.Meet.Lane
open Ruler (frame)
open Three (western)
open Quad.Pulse.Beat.Toggle.Meet (fence)

def digits (m : Nat) : Nat → List Nat
  | 0 => []
  | k+1 => m :: digits (2*m) k

@[simp] theorem count (m k : Nat) : (digits m k).length=k := by
  induction k generalizing m <;> simp [digits, *]

theorem high (a : Nat) : drop a.testBit 1=(a/2).testBit := by
  funext j
  rw [drop,←Nat.testBit_shiftRight,Nat.shiftRight_eq_div_pow]

theorem value (m k a : Nat) : total (digits m k) a.testBit=m*(a%2^k) := by
  induction k generalizing m a with
  | zero => simp [digits,total,Nat.mod_one]
  | succ k ih =>
    rw [digits,total,high,ih,Nat.toNat_testBit,Nat.pow_zero,Nat.div_one,
      Nat.pow_succ',Nat.mod_mul,Nat.mul_add,←Nat.mul_assoc,Nat.mul_comm 2 m]

theorem binary (m k a : Nat) (ha : a<2^k) : total (digits m k) a.testBit=m*a := by
  rw [value,Nat.mod_eq_of_lt ha]

theorem uint (m k a : Nat) (ha : a<2^k) (s : Tape) :
    Reset.Stored (frame (board (digits m k) a.testBit s) (ticks (digits m k)))
        (cut (digits m k)) (m*a) ∧
    drop (western (frame (board (digits m k) a.testBit s) (ticks (digits m k))))
        (cut (digits m k))=s := by
  rw [←binary m k a ha]
  exact full _ _ _

theorem area (w : List Nat) :
    width w=232+534*w.length+152*w.sum ∧ cost w=13+30*w.length+8*w.sum := by
  induction w with
  | nil => decide
  | cons m w ih =>
    simp only [width,cost,lane,wait,List.length_cons,List.sum_cons,ih.1,ih.2]
    omega

theorem schedule (w : List Nat) :
    cut w=754+534*w.length+152*w.sum ∧ ticks w=484+360*w.length+96*w.sum := by
  rw [cut,ray,ticks,date,base,(area w).1,(area w).2]
  omega

theorem series (m k : Nat) : (digits m k).sum=m*(2^k-1) := by
  have e : (digits m k).sum+m=m*2^k := by
    induction k generalizing m with
    | zero => simp [digits]
    | succ k ih =>
      rw [digits,List.sum_cons,Nat.pow_succ',←Nat.mul_assoc,Nat.mul_comm m 2,←ih]
      omega
  rw [Nat.mul_sub,Nat.mul_one]
  omega

theorem budget (m k : Nat) :
    cut (digits m k)=754+534*k+152*(m*(2^k-1)) ∧
    ticks (digits m k)=484+360*k+96*(m*(2^k-1)) := by
  simpa only [count,series] using schedule (digits m k)

theorem independent (w : List Nat) (hi : i<w.length) (hj : j<w.length)
    (e : site w i=site w j) : i=j := by
  have a : wire w (site w i)=some i := wire_eq.mpr ⟨hi,rfl⟩
  rw [e,wire_eq.mpr ⟨hj,rfl⟩] at a
  exact (Option.some.inj a).symm

theorem partialSum (w : List Nat) (j : Nat) : (w.take j).sum≤w.sum := by
  induction w generalizing j with
  | nil => simp
  | cons m w ih =>
    cases j with
    | zero => simp
    | succ j =>
      simp only [List.take_succ_cons,List.sum_cons]
      exact Nat.add_le_add_left (ih j) _

theorem contained (w : List Nat) (l : j<w.length) :
    -↑(cut w)<site w j ∧ site w j≤ -363 := by
  have e := partialSum w j
  rw [site,offset,(schedule w).1]
  omega

end Rule30.Selector.Weighted
