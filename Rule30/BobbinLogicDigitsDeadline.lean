import Rule30.BobbinLogicDigitsClock

/-! A common polynomial deadline in literal input length, even without
the original budget, program or operand labels. This bound is specific
to the compiled family. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Quinary
open HiddenTile.Ivy.Fifo (Word line tick)
set_option Elab.async false

theorem next_high (q : Digit) (u : Tape) : (send q u).ones.length ≤ 2*u.length := by
  induction u generalizing q with
  | nil => exact Nat.le_refl _
  | cons d u ih =>
    have v : ∀ p x : Digit, (put p x).length ≤ 2 := by decide
    have a := v q d
    have b := ih (next q d)
    rw [send.cons,pre,List.length_append,List.length_cons]
    omega

theorem bits (u : Tape) : (children u).length ≤ 5*u.length := by
  induction u with
  | nil => exact Nat.le_refl _
  | cons d u ih =>
    have v : ∀ x : Digit, (birth x).length ≤ 5 := by decide
    have a := v d
    rw [children,List.flatMap_cons,←children,List.length_append,List.length_cons]
    omega

theorem highs (x : Word) (j : Nat) :
    (read x (stamp x j)).ones.length ≤ 2^j*x.length := by
  induction j with
  | zero => rw [Nat.pow_zero,Nat.one_mul]; exact high_bound 0 x
  | succ j ih =>
    rw [stamp,generation,turn,Nat.pow_succ,Nat.mul_comm _ 2,Nat.mul_assoc]
    exact Nat.le_trans (next_high ..) (Nat.mul_le_mul_left 2 ih)

theorem duration (x : Word) (j : Nat) : stamp x (j+1) ≤ 5*2^j*x.length := by
  induction j with
  | zero =>
    rw [stamp,Nat.pow_zero,Nat.mul_one]
    change 0+x.length ≤ 5*x.length
    omega
  | succ j ih =>
    have h := Nat.le_trans (bits _) (Nat.mul_le_mul_left 5 (highs x j))
    have e : line source x (stamp x (j+1)) = children (read x (stamp x j)).ones := by
      rw [stamp,produced]
    rw [stamp,e,Nat.pow_succ,Nat.mul_comm _ 2,Nat.mul_left_comm 5 2,
      Nat.mul_assoc 2,Nat.mul_assoc 5]
    rw [Nat.mul_assoc] at ih
    omega

theorem estimate {L k : Nat} (h : 30*5^k ≤ L) : 5*2^(2+110*(k+1))*L ≤ L^49 := by
  have a : 2^110 ≤ 5^48 := by decide +kernel
  have b : 5*2^112 ≤ 30^48 := by decide +kernel
  have e := Nat.mul_le_mul b (Nat.pow_le_pow_left a k)
  rw [show 2+110*(k+1) = 112+110*k by omega,Nat.pow_add,Nat.pow_mul,
    ←Nat.mul_assoc 5,Nat.pow_succ L 48]
  apply Nat.mul_le_mul_right
  have g := Nat.pow_le_pow_left h 48
  rw [Nat.mul_pow,Nat.pow_right_comm] at g
  exact Nat.le_trans e g

theorem quiet (x : Word) (i j : Nat) (h : i ≤ j) (e : line source x i = []) :
    line source x j = [] := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction d with
  | zero => rw [Nat.add_zero,e]
  | succ d ih => rw [Nat.add_succ,tick,ih]; rfl

theorem uniform (p : CTS.Program) (k : Nat) (w : Word) :
    let x := input p k w
    (∃ i, line source x i = []) ↔ line source x (x.length^49) = [] := by
  let x := input p k w
  refine ⟨?_,fun h => ⟨_,h⟩⟩
  intro h
  have a := last p k w
  rw [if_pos ((exhaustion p k w).mp h),snapshot,Spool.tape] at a
  let d := 2+110*(k+1)
  have b : line source x (stamp x (d+1)) = [] := by
    rw [stamp,produced]
    change read x (stamp x d) = _ at a
    rw [a]
    rfl
  have l : 30*5^k ≤ x.length := by
    have e := Nat.pow_le_pow_right (by decide : 0 < 5) (Nat.le_add_right k w.length)
    have g := lower p k w
    change _ ≤ (input p k w).length
    omega
  have g := Nat.le_trans (duration x d) (estimate l)
  exact quiet x _ _ g b

end Rule30.ForwardLoom.Bobbin.Fifo.Quinary
