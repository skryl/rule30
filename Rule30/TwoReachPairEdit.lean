import Rule30.TwoReachPairRead

/-!
At any pair boundary one edit can change both the selected branch
and the next arithmetic operation. A compatible alternative retains
the same starting labels and quotient tests at future pair starts,
but may disagree on every intermediate label and both low bits.
-/
namespace Rule30.Two.Reach.Pair
open Ray (State Table)
open Register (Reg state decode swap)

variable {m : Nat}

def after (p : Table m) (s : State m) (i j : Nat) :=
  Register.later (program p s) (low s) (base m i) j

def resumed (p : Table m) (s : State m) (i : Nat) :=
  state (suffix p s i) (swap (low (atStart p s i)))

theorem changed (p : Table m) (s : State m) (i j : Nat) :
    decode (after p s i (j+1))=resumed p s i (j+1) := by
  have a := Register.future (program p s) (low s) (base m i) j
  have b := Register.decoded a.1 a.2.1
  rw [Register.resume,register] at b
  exact b

theorem steer (p : Table m) (s : State m) (i : Nat) :
    let x := input p s
    decode (after p s i (2*fields m))=
      update p (field s.pc x i) (swap (parity s.pc x i)) := by
  dsimp only
  rw [found,carried,show 2*fields m=2*fields m-1+1 by unfold fields;omega,
    changed,Nat.sub_add_cancel (by unfold fields;omega),resumed,block]

def Compatible (p : Table m) (s : State m) (i : Nat) (r : State m) :=
  low r=swap (low (atStart p s i)) ∧ ∀ n, aim p s (i+n)=aim p r n

theorem slice (p : Table m) (s : State m) (i n j : Nat) :
    resumed p s i (base m n+j)=
    state (suffix p s (i+n)) (resumed p s i (base m n)) j := by
  have e : base m (i+n)=base m i+base m n := by
    rw [base,base,base,Nat.mul_add,Nat.mul_add]
  unfold resumed
  induction j with
  | zero => rfl
  | succ j ih =>
    have z : suffix p s i (base m n+j)=suffix p s (i+n) j := by
      rw [suffix,suffix,e,Nat.add_assoc]
    rw [←Nat.add_assoc,state,state,ih,z]

theorem restart {p : Table m} {s r : State m} {i : Nat} (a : Compatible p s i r) (n : Nat) :
    resumed p s i (base m n)=low (atStart p r n) := by
  induction n with
  | zero =>
    rw [base,Nat.mul_zero,Nat.mul_zero]
    exact a.1.symm
  | succ n ih =>
    rw [base_step,slice,block,ih,a.2 n,aim,result,atStart,atStart,advance]

theorem alternate {p : Table m} {s r : State m} {i : Nat} (a : Compatible p s i r)
    {n : Nat} (h : 0<n) :
    decode (after p s i (base m n))=low (atStart p r n) := by
  have g : 0<base m n :=
    Nat.mul_pos (by decide) (Nat.mul_pos (by unfold fields;omega) h)
  rw [show base m n=base m n-1+1 by omega,changed,Nat.sub_add_cancel g,restart a]

def alteredPulse (p : Table m) (s : State m) (i n k : Nat) :=
  after p s i (place m n k) 7 ^^ after p s i (place m n k+1) 7

theorem altered_iff {p : Table m} {s r : State m} {i : Nat} (a : Compatible p s i r)
    {n k : Nat} (g : 0<n) (h : k<fields m) :
    alteredPulse p s i n k=true ↔ aim p r n=k := by
  have u (j : Nat) (l : 0<j) :
      after p s i j 7=(resumed p s i j).val.testBit 0 := by
    cases j with
    | zero => contradiction
    | succ j =>
      have d := (Register.future (program p s) (low s) (base m i) j).1
      rw [Register.resume,register] at d
      exact d
  have l : 0<base m n :=
    Nat.mul_pos (by decide) (Nat.mul_pos (by unfold fields;omega) g)
  have e : suffix p s i (place m n k)=slot p s (i+n) k false := by
    rw [suffix,show base m i+place m n k=place m (i+n) k by
      unfold place base;rw [Nat.mul_add (fields m),Nat.mul_add, Nat.add_assoc]]
    exact (positioned p s (i+n) h).1
  rw [alteredPulse,u _ (by unfold place;omega),u _ (by omega),←a.2]
  have w : resumed p s i (place m n k+1)=
      (slot p s (i+n) k false).step (resumed p s i (place m n k)) := by
    rw [resumed,state,e]
  rw [w]
  simp only [Register.Instruction.step,slot,query_iff,Bool.false_eq_true,if_false,aim,atStart]
  split <;> simp_all [(involution _).2,aim,atStart]

end Rule30.Two.Reach.Pair
