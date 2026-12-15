import Rule30.ForwardLoomMedianRaw

/-! Both U arms taken together occupy an exact multiple of
three. Every pass takes the same number of commands at its depth,
including after any failed divisibility test. -/
namespace Rule30.ForwardLoom.Median
open Sieve (Bits Phase Token token mode group group_add group_size train train_size)
open Sieve.Token

def rounded (m : Nat) := (m+1)/3
def retain (m : Nat) (b : Bool) := decide (m%3=0) && b

theorem rounding {d m : Nat} (h : radius (d+1) m) (b : Bool) :
    radius d (rounded m) ∧
    (rounded m=3^d ∧ retain m b=true ↔ m=3^(d+1) ∧ b=true) := by
  have := odd d
  simp only [radius,Nat.pow_succ,rounded,retain,Bool.and_eq_true,decide_eq_true_eq] at *
  exact ⟨by omega, fun g => ⟨by omega,g.2.2⟩,fun g => ⟨by omega,by omega,g.2⟩⟩

theorem triplets (m : Nat) : Sweep 0 (group U (3*m)) 0 (group U m) := by
  induction m with
  | zero => exact idle _
  | succ m ih =>
    rw [Nat.mul_succ,group_add,group_add U m]
    exact ih.join (check 0 (group U 3) (by decide +kernel))

theorem pairs (q : Phase) (h : q=0 ∨ q=8 ∨ q=16) (k : Nat) :
    Sweep q (group C (2*k)) q (group C k) := by
  induction k with
  | zero => exact idle _
  | succ k ih =>
    rw [Nat.mul_succ,group_add,group_add C k]
    apply ih.join
    rcases h with rfl|rfl|rfl <;> exact check _ (group C 2) (by decide +kernel)

theorem divide {m n : Nat} (h : m≤3*n) (b : Bool) :
    ∃ q : Phase, (q=0 ∨ q=8 ∨ q=16) ∧
      Sweep 0 (group U m) q (group U (rounded m)) ∧
      Sweep q (token (mode b)) q (token (mode (retain m b))) ∧
      Sweep q (group U (3*n-m)) 0 (group U (n-rounded m)) := by
  unfold rounded retain
  rcases (by omega : m%3=0 ∨ m%3=1 ∨ m%3=2) with a|a|a
  · rw [a,show (m+1)/3=m/3 by omega,show 3*n-m=3*(n-m/3) by omega]
    refine ⟨0,Or.inl rfl,?_,?_,triplets _⟩
    · have k := triplets (m/3)
      rwa [show 3*(m/3)=m by omega] at k
    cases b <;> exact check 0 (token (mode _)) (by decide +kernel)
  · rw [a,show (m+1)/3=m/3 by omega,show 3*n-m=2+3*(n-m/3-1) by omega]
    refine ⟨8,Or.inr (Or.inl rfl),?_,?_,?_⟩
    · rw [show group U m=group U (3*(m/3))++group U 1 by
        rw [←group_add,show 3*(m/3)+1=m by omega]]
      have g := (triplets (m/3)).join (check 0 (group U 1) (by decide +kernel))
      change Sweep _ _ 8 (group U (m/3) ++ []) at g
      rwa [List.append_nil] at g
    · cases b <;> exact check 8 (token (mode _)) (by decide +kernel)
    rw [group_add,show group U (n-m/3)=group U 1++group U (n-m/3-1) by
      rw [←group_add,show 1+(n-m/3-1)=n-m/3 by omega]]
    exact (check 8 (group U 2) (by decide +kernel)).join (triplets _)
  rw [a,show (m+1)/3=m/3+1 by omega,show 3*n-m=1+3*(n-(m/3+1)) by omega]
  refine ⟨16,Or.inr (Or.inr rfl),?_,?_,?_⟩
  · rw [show group U m=group U (3*(m/3))++group U 2 by
      rw [←group_add,show 3*(m/3)+2=m by omega],group_add U (m/3)]
    exact (triplets _).join (check 0 (group U 2) (by decide +kernel))
  · cases b <;> exact check 16 (token (mode _)) (by decide +kernel)
  rw [group_add]
  have e := (check 16 (group U 1) (by decide +kernel)).join (triplets (n-(m/3+1)))
  exact e

def cost (d : Nat) := 16*3^d+12*2^d+24

theorem reduce {d m : Nat} (h : radius (d+1) m) (b : Bool) :
    Walk (stage (d+1) m b) (cost (d+1)) (stage d (rounded m) (retain m b)) := by
  have l : m≤2*3^(d+1) := by unfold radius at h;omega
  have e : 2*3^(d+1)=3*(2*3^d) := by rw [Nat.pow_succ];omega
  have L : (tape (d+1) m b).length=cost (d+1) := by
    rw [tape,pair,List.length_append,train_size,group_size,show (token U).length=8 from rfl,cost]
    omega
  obtain ⟨q,z,a,u,r⟩ := divide (e ▸ l) b
  have k : Sweep 0 (tape (d+1) m b) 0 (tape d (rounded m) (retain m b)) := by
    rw [tape,e,show 2^(d+1)=2*2^d from Nat.pow_succ']
    exact (a.join ((pairs q z _).join u)).join r
  rw [←L]
  exact k.pass

end Rule30.ForwardLoom.Median
