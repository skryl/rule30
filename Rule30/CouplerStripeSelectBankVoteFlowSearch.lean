import Rule30.CouplerStripeSelectBankVoteFlowBound

/-! Bounded search enumerates the proved starts. The actual
local rule can simply follow the guard until it falls. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Flow
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Switch.Register (right)
attribute [local irreducible] Switch.Register.right

def search (x : Row) (i : Int) (t : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => if right x t (i+1) then search x i (t+1) n+1 else 0

def wait (x : Row) (j i : Int) (t : Nat) := search x i t (j-i-1).toNat

variable {x : Row} {i j : Int} {t n : Nat}

theorem searchBound (x : Row) (i : Int) (t n : Nat) : search x i t n≤n := by
  induction n generalizing t with
  | zero => rw [search];omega
  | succ n ih =>
    rw [search]
    split
    · exact Nat.succ_le_succ (ih _)
    omega

theorem inc {d : Nat} (b : right x t (i+1)=true) (h : First x i (t+1) d) :
    First x i t (d+1) := by
  refine ⟨?_,?_⟩
  · intro u l
    cases u with
    | zero => exact b
    | succ u =>
      rw [show t+(u+1)=t+1+u by omega]
      exact h.waiting u (by omega)
  rw [show t+(d+1)=t+1+d by omega,h.openAt]

theorem first (e : ∃d : Nat,d≤n ∧ right x (t+d) (i+1)=false) :
    First x i t (search x i t n) := by
  induction n generalizing t with
  | zero =>
    obtain ⟨d,l,g⟩ := e
    rw [show d=0 by omega] at g
    exact ⟨fun _ h => False.elim (by rw [search] at h;omega),g⟩
  | succ n ih =>
    rw [search]
    cases u : right x t (i+1) with
    | false =>
      simp only [Bool.false_eq_true,if_false]
      exact ⟨fun _ h => False.elim (by omega),u⟩
    | true =>
      rw [if_pos rfl]
      apply inc u
      apply ih
      obtain ⟨d,l,g⟩ := e
      have v : 0<d := by
        by_cases z : d=0
        · rw [z,Nat.add_zero,u] at g
          contradiction
        omega
      exact ⟨d-1,by omega,by rw [show t+1+(d-1)=t+d by omega,g]⟩

theorem due (h : Beacon x j) (l : i+1<j) (t : Nat) :
    First x i t (wait x j i t) := first (eventual h l t)

end Rule30.WriteChain.Select.Bank.Vote.Flow
