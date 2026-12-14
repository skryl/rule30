import Rule30.CompassRadixDigit

/-!
The detector does not read the program. A separate decoder reads
any chosen program position and the complete count at every return.
Distinct programs with different actual maxima give disjoint sets
of ranks forever.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Radix

def program (w n : Nat) : Nat → Nat
  | 0 => maximum n w
  | i+1 => program (w+1) (n >>> (w+1)) i

def setting (w : Nat) (p : Program) : Nat → Nat
  | 0 => top w p
  | i+1 => setting (w+1) p.tail i

theorem retained {w : Nat} (a : 0<w) (p : Program) (c i : Nat) :
    program w (rank w p c) i=setting w p i := by
  induction i generalizing w p c with
  | zero => exact (first a p c).1
  | succ i ih =>
    rw [program,setting,tailRank a,ih (Nat.succ_pos _)]

theorem separate {w i : Nat} {p q : Program} (a : 0<w)
    (h : setting w p i≠setting w q i) (c d : Nat) :
    rank w p c≠rank w q d := by
  intro e
  apply h
  rw [←retained a p c,←retained a q d,e]

def value (w n : Nat) : Nat :=
  if n=0 then 0 else
    (maximum n w+1)*value (w+1) (n >>> (w+1))+digit w n
termination_by n
decreasing_by
  rw [Nat.shiftRight_eq_div_pow]
  apply Nat.div_lt_self (by omega)
  rw [Nat.pow_succ]
  have := Nat.two_pow_pos w;omega

theorem peel (w n : Nat) :
    value w n=(maximum n w+1)*value (w+1) (n >>> (w+1))+digit w n := by
  rw [value]
  split
  · rename_i e
    rw [e,Nat.zero_shiftRight,value,if_pos rfl,Nat.mul_zero,Nat.zero_add,digit]
    simp only [Nat.zero_testBit,Bool.false_eq_true,if_false]
    by_cases z : 0<Gray.index (Gray.gray 0)
    · have f := Sweep.small z
      simp [Gray.gray] at f
    omega
  rfl

theorem recover {w : Nat} (a : 0<w) (p : Program) (c : Nat) :
    value w (rank w p c)=c := by
  by_cases h : p=[] ∧ c=0
  · obtain ⟨rfl,rfl⟩ := h
    rw [rank,if_pos (by simp),value,if_pos rfl]
  rw [peel,tailRank a,(first a p c).1,(first a p c).2,
    recover (Nat.succ_pos w),Nat.div_add_mod]
termination_by p.length+c
decreasing_by exact smaller h

end Rule30.Rotor.Front.Pair.Compass.Radix
