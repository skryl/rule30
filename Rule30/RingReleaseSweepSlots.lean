import Rule30.RingReleaseSweepRun

/-! A fixed ray for the operand and a different fixed ray for the
answer, at every visit. Before a record opens it is independent of
the visits to older records. -/
namespace Rule30.RingRelease.Sweep
open RingScan
set_option Elab.async false
set_option maxHeartbeats 1100000

def base (n j : Nat) := size n-size (j+1)
def length (j : Nat) := width (delay j)
variable {j k n i : Nat}

theorem inside (l : j<n) :
    base n j≤pin n j ∧ pin n j<target n j ∧ target n j<size n ∧
    base n j+length j=target n j+1 := by
  have a := longer (show j+1≤n from l)
  unfold pin target base length
  rw [extent] at a ⊢
  unfold width tap at *
  omega

theorem apart (l : j<k) (u : k<n) : target n k<base n j := by
  have a := earlier u
  have b := longer (show j+1≤k from l)
  unfold target base;omega

theorem cover (h : i<size n) : ∃ j<n,base n j≤i ∧ i<base n j+length j := by
  induction n generalizing i with
  | zero => exact False.elim (Nat.not_lt_zero _ h)
  | succ n ih =>
    rw [extent] at h
    by_cases p : i<width (delay n)
    · refine ⟨n,by omega,?_⟩
      rw [base,Nat.sub_self,length];omega
    obtain ⟨j,l,a,b⟩ := ih (i:=i-width (delay n)) (by omega)
    have := longer (show j+1≤n from l)
    unfold base at *
    refine ⟨j,by omega,?_⟩;rw [extent];omega

variable (f : Program) (e : Tape)

theorem prior (l : j<k) (u : i<length j) :
    memory f e k (base k j+i)=tape (record f e j) i := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases p : j=k
    · subst k;rw [base,Nat.sub_self,Nat.zero_add,memory,left _ _ (show i<width (delay j) from u)]
    have := longer (show j+1≤k by omega)
    rw [memory,show base (k+1) j+i=width (delay k)+(base k j+i) by
      unfold base;rw [extent];omega,right,ih (by omega)]

theorem available (l : j≤k) (u : k<n) (p : i<length j) :
    passes (board f e n) (depth k) (base n j+i)=tape (record f e j) i := by
  have a := longer (show j+1≤k+1 by omega)
  have b := longer (show k+1≤n from u)
  have g := inside (show j<k+1 by omega)
  have d := later (show k<k+1 by omega)
  rw [show base n j+i=size n-size (k+1)+(base (k+1) j+i) by unfold base;omega,
    intact f e (show k+1≤n from u) (by omega),exposed f e _ _ (by omega),
    prior _ _ (by omega) p]

theorem pending (l : k<j) (u : j<n) (p : i<length j) :
    passes (board f e n) (depth k) (base n j+i)=
      steps (tape (record f e j)) (depth j-depth k) i := by
  have a := later l
  have b := later (show j<j+1 by omega)
  rw [base,intact f e (show j+1≤n from u) (by omega),board,release _ _ _ _ (by omega),
    room,left _ _ (show i<width (delay j) from p)]

theorem value (l : j≤k) (u : k<n) :
    passes (board f e n) (depth k) (pin n j)=data f e j := by
  have p : tap (delay j)<length j := by unfold length tap width;omega
  rw [show pin n j=base n j+tap (delay j) by rfl,available f e l u p,record,literal,written,
    delta,if_pos rfl];rfl

end Rule30.RingRelease.Sweep
