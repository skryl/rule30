import Rule30.TwoFiveVelocityCarryTable

/-! Each packed lane holds one 22-bit strip and 202 further bits
of background. A 101-tick evolution therefore has disjoint cones
for all 32 requested outputs. -/
namespace Rule30.Two.Feedback.Five.Arrival.Carry
open Rotor.Front (evolve E)
open Rotor.Front.Pair.Compass.DoubleTape.Direction (stockWord)

def Lane (x i v : Nat) := ∀ j<22, x.testBit (224*i+j)=v.testBit j

def get : List Nat → Nat → Nat
  | [],_ => 0
  | v::_,0 => v
  | _::xs,i+1 => get xs i

variable {x z v i j n : Nat} {xs : List Nat}

private theorem masked (j : Nat) : (4194303:Nat).testBit j=decide (j<22) := by
  rw [show (4194303:Nat)=Rule30.Plan.Packed.ones 22 by decide,Rule30.Plan.Packed.ones_bit]

private theorem repeated.bit (hv : v<2^224) (hi : i<n) (hj : j<224) :
    (repeated v n).testBit (224*i+j)=v.testBit j := by
  induction i generalizing n with
  | zero =>
    cases n with
    | zero => omega
    | succ n =>
      rw [repeated,Nat.mul_zero,Nat.zero_add,Nat.testBit_or,Nat.testBit_shiftLeft,
        decide_eq_false (by omega),Bool.false_and,Bool.or_false]
  | succ i ih =>
    cases n with
    | zero => omega
    | succ n =>
      have h : v<2^(224*(i+1)+j) :=
        Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by decide) (by omega))
      rw [repeated,Nat.testBit_or,Nat.testBit_lt_two_pow h,Bool.false_or,Nat.testBit_shiftLeft,
        decide_eq_true (by omega),Bool.true_and,show 224*(i+1)+j-224=224*i+j by omega,ih (by omega)]

private theorem pack.read (h : i<xs.length) : Lane (pack xs) i (get xs i) := by
  intro j hi
  induction xs generalizing i with
  | nil => simp at h
  | cons x xs ih =>
    cases i with
    | zero =>
      rw [pack,get,Nat.mul_zero,Nat.zero_add,Nat.testBit_or,Nat.testBit_shiftLeft,
        decide_eq_false (by omega),Bool.false_and,Bool.or_false,Nat.testBit_and,
        masked,decide_eq_true hi,Bool.and_true]
    | succ i =>
      rw [pack,get,Nat.testBit_or,Nat.testBit_shiftLeft,decide_eq_true (by omega),
        Bool.true_and,Nat.testBit_and,masked,decide_eq_false (by omega),
        Bool.and_false,Bool.false_or,show 224*(i+1)+j-224=224*i+j by omega]
      exact ih (by simpa using h)

private theorem separate (h : ∀ k<n+2*j, x.testBit (224*i+k)=v.testBit k)
    (k : Nat) (hk : k<n) :
    (evolve x j).testBit (224*i+k)=(evolve v j).testBit k := by
  induction j generalizing x v with
  | zero => exact h _ (by omega)
  | succ j ih =>
    rw [evolve,evolve]
    apply ih
    intro r hr
    simp only [E,Nat.testBit_xor,Nat.testBit_or,Nat.testBit_shiftRight]
    rw [h _ (by omega),Nat.add_left_comm 1,Nat.add_left_comm 2,h _ (by omega),h _ (by omega)]

private theorem Lane.step (h : Lane x i v) (hi : i<32) (bound : v<2^22) :
    Lane (evolve ((x &&& mask) ||| upper) 101) i
      (evolve (v ||| (stockWord <<< 22)) 101 &&& 4194303) := by
  intro j hj
  rw [Nat.testBit_and,masked,decide_eq_true hj,Bool.and_true]
  apply separate (n:=22) _ _ hj
  intro k hk
  rw [Nat.testBit_or,Nat.testBit_and,mask,upper,
    repeated.bit (by decide) hi (by omega),repeated.bit (by decide) hi (by omega),
    masked,Nat.testBit_or]
  by_cases lt : k<22
  · rw [decide_eq_true lt,Bool.and_true,h _ lt]
  rw [decide_eq_false lt,Bool.and_false,Bool.false_or]
  rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le bound
    (Nat.pow_le_pow_right (by decide) (by omega : 22≤k))),Bool.false_or]

private theorem Lane.run (h : Lane x i v) (hi : i<32) (bound : v<2^22) (k : Nat) :
    Lane (sweep x k) i (trail v k) := by
  induction k generalizing x v with
  | zero => exact h
  | succ k ih =>
    rw [sweep,trail]
    exact ih (h.step hi bound) (Nat.lt_of_le_of_lt Nat.and_le_right (by decide))

private theorem trail.bound (v : Nat) (k : Nat) (pos : 0<k) : trail v k<2^22 := by
  cases k with
  | zero => omega
  | succ k =>
    have b (a : Nat) (m : Nat) (ha : a<2^22) : trail a m<2^22 := by
      induction m generalizing a with
      | zero => exact ha
      | succ m ih =>
        rw [trail]
        exact ih _ (Nat.lt_of_le_of_lt Nat.and_le_right (by decide))
    rw [trail]
    exact b _ k (Nat.lt_of_le_of_lt Nat.and_le_right (by decide))

private theorem get.small (h : xs.all (fun w => decide (w<4194304))=true) (i : Nat) :
    get xs i<2^22 := by
  induction xs generalizing i with
  | nil => rw [get];decide
  | cons x xs ih =>
    simp only [List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at h
    cases i with
    | zero => exact h.1
    | succ i => exact ih h.2 _

def Sequence (x z : Nat) : List Nat → Prop
  | [] => trail x 160=z
  | v::vs => trail x 160=v ∧ Sequence v z vs

private theorem of_indices (h : ∀ i, i<xs.length+1 →
    trail (get (x::xs) i) 160=get (xs++[z]) i) : Sequence x z xs := by
  induction xs generalizing x with
  | nil => exact h 0 (by decide)
  | cons u us ih =>
    rw [Sequence]
    exact ⟨h 0 (by simp),ih (fun j hj => h (j+1) (by simpa using hj))⟩

theorem verify.sequence (h : verify x z xs) (len : xs.length=31) (bound : x<2^22) :
    Sequence x z xs := by
  have small : (x::xs).all (fun w => decide (w<4194304))=true := by
    have r := h.2
    rw [List.all_append,Bool.and_eq_true] at r
    rw [List.all_cons,r.1,decide_eq_true bound];rfl
  apply of_indices
  intro k hk
  have lt : k<32 := by omega
  have first := pack.read (xs:=x::xs) (i:=k) (by simpa using hk)
  have last := pack.read (xs:=xs++[z]) (i:=k) (by simpa using hk)
  have run := first.run lt (get.small small _) 160
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases lo : j<22
  · have f := congrArg (fun a => Nat.testBit a (224*k+j)) h.1
    dsimp only at f
    rw [Nat.testBit_and,mask,repeated.bit (by decide) lt (by omega),masked,
      decide_eq_true lo,Bool.and_true,run _ lo,last _ lo] at f
    exact f
  rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (trail.bound _ _ (by decide))
      (Nat.pow_le_pow_right (by decide) (by omega : 22≤j))),
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (get.small h.2 k)
      (Nat.pow_le_pow_right (by decide) (by omega : 22≤j)))]

end Rule30.Two.Feedback.Five.Arrival.Carry
