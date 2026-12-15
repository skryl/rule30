import Rule30.ForwardLoomPhaseLength

/-! The remaining placement and middle-frame contributions
are strictly increasing and their sum fits the precision. -/
namespace Rule30.SparseTag.Tuned
open ForwardLoom.History (tag index pad cancel)
open Duel (address)

def amount (N m : Nat) := 286*(2^(N+1)*m)+2*bump m

variable {N m n : Nat} {b c : Bool}

theorem room (a : 14*(m+4)≤N) : amount N m<2^(address N) := by
  have l : 286*(2^(N+1)*m)<2^(3*N+8) := by
    have r := Nat.lt_of_le_of_lt (by omega : m≤N) (Nat.lt_two_pow_self (n:=N))
    apply Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left
      (Nat.mul_lt_mul_of_pos_left r (Nat.two_pow_pos _)) (by decide : 0<286))
    apply Nat.le_trans (Nat.mul_le_mul_right _ (by decide : 286≤2^9))
    rw [←Nat.pow_add,←Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have u : 2*bump m≤2^(3*N+8) := by
    rw [bump,←Nat.mul_assoc,←Nat.pow_succ']
    apply Nat.le_trans (Nat.mul_le_mul_left _ (by decide : 262143≤2^18))
    rw [←Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  rw [amount,show address N=3*N+8+1 by unfold address;omega,Nat.pow_succ 2 (3*N+8)]
  omega

theorem increases (N : Nat) (l : m<n) : amount N m<amount N n := by
  have h := Nat.mul_lt_mul_of_pos_left l (Nat.two_pow_pos (N+1))
  have g : bump m≤bump n :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
  unfold amount
  omega

theorem form (N m : Nat) (b : Bool) :
    label N m b=tag N (bias N) 0+2*lead b+amount N m := by
  unfold label amount tag ForwardLoom.History.index
  rw [Nat.mul_zero]
  omega

theorem operands (a : 14*(m+4)≤N) (d : 14*(n+4)≤N)
    (h : label N m b%2^(address N)=label N n c%2^(address N)) : m=n ∧ b=c := by
  have f := branch (by omega : 32≤N) (Nat.le_refl N) (by unfold address;omega) h
  subst c
  rw [form,form] at h
  have g := cancel (Nat.two_pow_pos _) h
  rw [Nat.mod_eq_of_lt (room a),Nat.mod_eq_of_lt (room d)] at g
  rcases Nat.lt_trichotomy m n with l|l|l
  · exact False.elim ((Nat.ne_of_lt (increases N l)) g)
  · exact ⟨l,rfl⟩
  exact False.elim ((Nat.ne_of_lt (increases N l)) g.symm)

end Rule30.SparseTag.Tuned
