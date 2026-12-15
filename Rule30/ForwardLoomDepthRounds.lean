import Rule30.ForwardLoomDepthWalk

/-! The exact delayed exposure on a tie. The number of silent
full generated passes is the two-adic valuation of m+1. -/
namespace Rule30.SparseTag.Depth

def core (m : Nat) : Nat := if m%2=1 then core (m/2) else m
termination_by m
decreasing_by omega

def rounds (m : Nat) : Nat := if m%2=1 then rounds (m/2)+1 else 0
termination_by m
decreasing_by omega

def prior (m : Nat) := 28*(m-core m)
def joint (m : Nat) := size m m+prior m+7*core m
def index (m : Nat) := joint m+3
def address (m : Nat) := 3*index m

variable (m : Nat) (b : Bool)

theorem odd : core (2*m+1)=core m ∧ rounds (2*m+1)=rounds m+1 := by
  rw [core,rounds,if_pos (by omega : (2*m+1)%2=1),if_pos (by omega : (2*m+1)%2=1),
    show (2*m+1)/2=m by omega]
  exact ⟨rfl,rfl⟩

theorem even : core (2*m)=2*m ∧ rounds (2*m)=0 := by
  rw [core,rounds,if_neg (by omega : (2*m)%2≠1),if_neg (by omega : (2*m)%2≠1)]
  exact ⟨rfl,rfl⟩

theorem factor :
    core m≤m ∧ core m%2=0 ∧ 2^rounds m*(core m+1)=m+1 := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases h : m%2=0
    · rw [show m=2*(m/2) by omega,(even _).1,(even _).2,Nat.pow_zero,Nat.one_mul]
      omega
    have f := ih (m/2) (by omega)
    rw [show m=2*(m/2)+1 by omega,(odd _).1,(odd _).2,Nat.pow_succ',Nat.mul_assoc]
    omega

theorem arbitrary (d : Nat) : rounds (2^d-1)=d ∧ core (2^d-1)=0 := by
  induction d with
  | zero => exact ⟨(even 0).2,(even 0).1⟩
  | succ d ih =>
    have := Nat.two_pow_pos d
    rw [Nat.pow_succ,show 2^d*2-1=2*(2^d-1)+1 by omega,(odd _).1,(odd _).2,ih.1,ih.2]
    exact ⟨rfl,rfl⟩

theorem descent : Walk (stage m b) (prior m) (stage (core m) b) := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases h : m%2=0
    · rw [prior,show m=2*(m/2) by omega,(even _).1,Nat.sub_self,Nat.mul_zero]
      exact Walk.refl _
    have f := ih (m/2) (by omega)
    have g := (factor (m/2)).1
    have r (n : Nat) (l : core n≤n) : prior (2*n+1)=14*(2*n+1+1)+prior n := by
      rw [prior,prior,(odd _).1]
      omega
    rw [show m=2*(m/2)+1 by omega,r _ g,(odd _).1]
    exact (reduce _ _).compose f

theorem lower : size m m≤joint m ∧ 42*m+31≤3*joint m := by
  unfold joint size
  omega

end Rule30.SparseTag.Depth
