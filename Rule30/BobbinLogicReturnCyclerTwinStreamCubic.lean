import Rule30.BobbinLogicReturnCyclerTwinStreamTimer

/-! A cubic upper bound on waiting fields, including both connectors.
The size counts actual labels before any sharing of repeated data. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Stream.Parallel.Switch.Store
set_option Elab.async false

def allowance := openField.length + closeField.length + 4

theorem packSize (u : Tape) : (pack u).length≤5*u.length+4 := by
  rw [pack,bank,List.length_map]
  exact Fifo.cost _ _ _

theorem doubled (k n : Nat) (l : n<2^k) (u : Tape) :
    (timer n u).length≤8^k*(allowance+u.length) := by
  induction k generalizing n u with
  | zero =>
    rw [show n=0 by omega,timer,Nat.pow_zero,Nat.one_mul]
    omega
  | succ k ih =>
    have h : 1≤8^k := Nat.pow_pos (by decide)
    rw [Nat.pow_succ] at l
    cases n with
    | zero =>
      rw [timer]
      exact Nat.le_trans (Nat.le_add_left _ _) (Nat.le_mul_of_pos_left _ (by omega))
    | succ m =>
      have a := ih (m/2) (by omega) openField
      have b := ih (m/2) (by omega) closeField
      have c := ih (m-m/2) (by omega) u
      have d := packSize (timer (m-m/2) u)
      rw [timer,List.length_append,List.length_append,Nat.pow_succ,Nat.mul_comm _ 8,
        Nat.mul_assoc]
      simp only [allowance,Nat.mul_add,Nat.mul_one] at a b c ⊢
      omega

theorem cubic (n : Nat) (u : Tape) :
    (timer n u).length≤(8*(n+1)^3)*(allowance+u.length) := by
  let k := (n+1).log2
  have i : n+1<2^(k+1) := (Nat.log2_lt (by omega)).mp (Nat.lt_succ_self _)
  have j : 2^k≤n+1 := Nat.log2_self_le (by omega)
  apply Nat.le_trans (doubled (k+1) n (by omega) u)
  apply Nat.mul_le_mul_right
  rw [Nat.pow_succ,Nat.mul_comm _ 8,show 8^k=(2^k)^3 by
    rw [←Nat.pow_mul,Nat.mul_comm,Nat.pow_mul]]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left j _)

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Stream.Parallel.Switch.Store
