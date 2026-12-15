import Rule30.TwoReachPairQuery

/-!
One block per pair of instructions. Only one slot is enabled.
The first half of that slot inverts the physical low site. The
second half applies the two-step map at the carried input address.
-/
namespace Rule30.Two.Reach.Pair
open Ray (State Table)
open Register (Reg Program Instruction state)

variable {m : Nat}

def flip (r : Reg) : Reg := [1,0,3,2][r.val]!

theorem involution (r : Reg) : flip (flip r)=r ∧ (flip r).val.testBit 0=(!r.val.testBit 0) := by
  decide +revert +kernel

def slot (p : Table m) (s : State m) (i k : Nat) (b : Bool) : Instruction :=
  ⟨query p s i k,fun on r => if on then
    (if b then update p k (flip r) else flip r) else r⟩

def program (p : Table m) (s : State m) : Program := fun j =>
  slot p s (j/2/fields m) (j/2%fields m) (decide (j%2=1))

def base (m i : Nat) := 2*(fields m*i)
def place (m i k : Nat) := base m i+2*k
def atStart (p : Table m) (s : State m) (i : Nat) := source p s (2*i)
def aim (p : Table m) (s : State m) (i : Nat) := tag (atStart p s i)
def suffix (p : Table m) (s : State m) (i : Nat) : Program :=
  fun j => program p s (base m i+j)

theorem base_step (m i : Nat) : base m (i+1)=base m i+2*fields m := by
  unfold base
  rw [Nat.mul_succ,Nat.mul_add]

theorem positioned (p : Table m) (s : State m) (i : Nat) {k : Nat} (h : k<fields m) :
    program p s (place m i k)=slot p s i k false ∧
    program p s (place m i k+1)=slot p s i k true := by
  have a : 0<fields m := by unfold fields;omega
  have e : (fields m*i+k)/fields m=i := by
    rw [Nat.mul_add_div a,Nat.div_eq_of_lt h,Nat.add_zero]
  have d : (fields m*i+k)%fields m=k := by rw [Nat.mul_add_mod,Nat.mod_eq_of_lt h]
  have l : place m i k=2*(fields m*i+k) := (Nat.mul_add _ _ _).symm
  simp only [program,l,Nat.mul_add_div (by decide : 0<2),Nat.mul_add_mod,
    show ∀ j : Nat, 2*j/2=j by intro j;omega,show ∀ j : Nat, 2*j%2=0 by intro j;omega,
    show 1/2=0 by rfl,Nat.add_zero,e,d]
  exact ⟨rfl,rfl⟩

theorem respond (p : Table m) (s : State m) (i k : Nat) (r : Reg) :
    (slot p s i k true).step ((slot p s i k false).step r)=
      if aim p s i=k then update p k r else r := by
  simp only [Instruction.step,slot,query_iff,aim,atStart,if_true,Bool.false_eq_true,if_false]
  split <;> simp [(involution _).1]

theorem walk (p : Table m) (s : State m) (i : Nat) (r : Reg) {k : Nat}
    (h : k≤fields m) :
    state (suffix p s i) r (2*k)=
      if aim p s i<k then update p (aim p s i) r else r := by
  induction k with
  | zero => simp [state]
  | succ k ih =>
    have f := positioned p s i h
    have u : suffix p s i (2*k)=slot p s i k false := f.1
    have v : suffix p s i (2*k+1)=slot p s i k true := by
      rw [suffix,←Nat.add_assoc];exact f.2
    rw [Nat.mul_succ,state,state,v,u,respond,ih (by omega)]
    by_cases e : aim p s i=k
    · rw [if_pos e,if_neg (by omega),if_pos (by omega),e]
    rw [if_neg e]
    by_cases a : aim p s i<k
    · rw [if_pos a,if_pos (by omega)]
    rw [if_neg a,if_neg (by omega)]

theorem block (p : Table m) (s : State m) (i : Nat) (r : Reg) :
    state (suffix p s i) r (2*fields m)=update p (aim p s i) r := by
  rw [walk _ _ _ _ (Nat.le_refl _),if_pos (show aim p s i<fields m from bounded _)]

theorem shift (p : Table m) (s : State m) (i j : Nat) :
    state (program p s) (low s) (base m i+j)=
      state (suffix p s i) (state (program p s) (low s) (base m i)) j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [←Nat.add_assoc,state,state,ih];rfl

theorem register (p : Table m) (s : State m) (i : Nat) :
    state (program p s) (low s) (base m i)=low (atStart p s i) := by
  induction i with
  | zero =>
    rw [base,Nat.mul_zero,Nat.mul_zero]
    rfl
  | succ i ih =>
    rw [base_step,shift,ih,block,aim,result,atStart,atStart,advance]

end Rule30.Two.Reach.Pair
