import Rule30.CouplerStripeSelectHandoff

/-! Changing one independent program bit, even after
arbitrarily many earlier calls, exchanges the next address choice.
The complete set of other input bits stays identical. -/
namespace Rule30.WriteChain.Select
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

def mode (p q f : Bool) : Record := ⟨p,q,f⟩

theorem one (p q : Bool) (k : Nat) :
    ((word (mode p q false)).testBit k ^^ (word (mode p q true)).testBit k)=decide (k=0) := by
  by_cases u : k<11
  · have check (a c : Bool) (j : Fin 11) :
        ((word (mode a c false)).testBit j.val ^^ (word (mode a c true)).testBit j.val)=
          decide (j.val=0) := by decide +revert +kernel
    exact check p q ⟨k,u⟩
  rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (width _)
      (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt u))),
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (width _)
      (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt u))),decide_eq_false (by omega)]
  rfl

theorem modeSize (z : List Bool) (xs ys : List Record) (r s : Record) :
    size z (xs++r::ys)=size z (xs++s::ys) := by
  simp [size]

theorem bit (z : List Bool) (xs : List Record) (p q : Bool) (ys : List Record) (k : Nat) :
    (tape z (xs++mode p q false::ys) k ^^ tape z (xs++mode p q true::ys) k)=
      decide (k=size z ys) := by
  induction xs with
  | nil =>
    rw [List.nil_append,List.nil_append,tape,tape]
    split
    · rw [Bool.xor_self,decide_eq_false (by omega)]
    rw [one]
    by_cases v : k=size z ys
    · rw [decide_eq_true (by omega),decide_eq_true v]
    rw [decide_eq_false (by omega),decide_eq_false v]
  | cons r xs ih =>
    rw [List.cons_append,List.cons_append,tape,tape,
      modeSize z xs ys (mode p q false) (mode p q true)]
    split
    · exact ih
    have e := longer z xs (mode p q true::ys)
    have d := large (stage z ys)
    rw [grow] at e
    rw [Bool.xor_self,decide_eq_false (by unfold ticks at e;omega)]

theorem single (z : List Bool) (xs : List Record) (p q : Bool)
    (ys : List Record) (b : Bool) (j : Int) :
    (seed z (xs++mode p q false::ys) b j ^^ seed z (xs++mode p q true::ys) b j)=
      decide (j=↑(size z ys)) := by
  rw [seed,seed,modeSize z xs ys (mode p q false) (mode p q true)]
  split
  · rw [decide_eq_false (by omega)];rfl
  split
  · rw [bit]
    by_cases v : j=↑(size z ys)
    · rw [decide_eq_true (by omega),decide_eq_true v]
    rw [decide_eq_false (by omega),decide_eq_false v]
  have e := longer z xs (mode p q true::ys)
  have d := large (stage z ys)
  rw [grow] at e
  rw [Bool.xor_self,decide_eq_false (by unfold ticks at e;omega)]

end Rule30.WriteChain.Select
