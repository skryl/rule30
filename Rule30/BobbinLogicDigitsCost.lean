import Rule30.BobbinLogicDigitsSource

/-! The template size is distinct from raw elapsed command time. The two
unary counts grow exponentially in the number of encoded bits. This
particular compiler also duplicates data exponentially in its budget. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Quinary
open HiddenTile.Ivy.Fifo (Word table)
set_option Elab.async false

theorem bounds (w : Word) : 2*place w ≤ digits w ∧ digits w < 3*place w := by
  induction w with
  | nil => exact ⟨Nat.le_refl _,by decide⟩
  | cons b w ih =>
    rw [place_cons,digits]
    have h : b.toNat ≤ 1 := by cases b <;> decide
    omega

def literals : Form → Nat
  | .literal u => u.length
  | .head | .size => 0
  | .join a b => literals a + literals b

def heads : Form → Nat
  | .head => 1
  | .size | .literal _ => 0
  | .join a b => heads a + heads b

def sizes : Form → Nat
  | .size => 1
  | .head | .literal _ => 0
  | .join a b => sizes a + sizes b

theorem length (f : Form) (w : Word) :
    (eval w f).length = literals f + heads f * first w + sizes f * place w := by
  induction f with
  | literal => simp [eval,literals,heads,sizes]
  | head | size => simp [eval,literals,heads,sizes,Reel.ticks_size]
  | join f g i j =>
    rw [eval,List.length_append,literals,heads,sizes,Nat.add_mul,Nat.add_mul,i,j]
    omega

theorem feed_size (f : Reel.Dial.Form) : sizes (feed f) = 0 := by
  induction f with
  | literal | pulse => rfl
  | join f g i j => rw [feed,sizes,i,j]

theorem selected_size (c : Digit → Tape) : sizes (select c) = 0 := feed_size _

theorem gate_size (b : Digit → Bool) : sizes (gate b) = 1 := by
  rw [gate,sizes,sizes,selected_size,selected_size]
  rfl

theorem copies_size (c : Digit → Nat) (k : Nat) : sizes (copies c k) = k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [copies,sizes,gate_size,ih]

theorem affine_size (c d : Digit → Nat) : sizes (affine c d) = span c := by
  rw [affine,sizes,copies_size,selected_size,Nat.add_zero]

theorem step_size (a : Word) : 5 ≤ sizes (nextSize a) := by
  rw [nextSize,quotient,sizes,sizes,affine_size]
  have h : 1 ≤ place a := Nat.pow_pos (by decide : 0 < 5)
  change 5 ≤ 0 + (1+1+place a+1+1) + 0
  omega

theorem lift_size (a : Word) (f : Form) : 5*sizes f ≤ sizes (lift a f) := by
  induction f with
  | literal | head => exact Nat.zero_le _
  | size => exact step_size a
  | join f g i j =>
    rw [sizes,Nat.mul_add,lift,sizes]
    exact Nat.add_le_add i j

theorem reserve (p : CTS.Program) (t k : Nat) : 5^k ≤ sizes (job p t k) := by
  induction k generalizing t with
  | zero =>
    rw [job,sizes,show sizes header = 1 by rfl]
    exact Nat.le_add_right _ _
  | succ k ih =>
    rw [job,sizes,Nat.pow_succ,Nat.mul_comm]
    exact Nat.le_trans (Nat.mul_le_mul_left 5 (ih (t+1)))
      (Nat.le_trans (lift_size ..) (Nat.le_add_left ..))

theorem binary (p : CTS.Program) (k : Nat) (w : Word) :
    let f := job p 0 k
    (input p k w).length =
      30 * (literals f + heads f * first w + sizes f * place w) + 16 := by
  dsimp only
  rw [input,Spool.input,Fifo.load.length,List.length_append,Spool.sizePack,length,
    show Spool.endPiece.length = 3 by rfl]
  omega

theorem lower (p : CTS.Program) (k : Nat) (w : Word) :
    30 * 5^(k+w.length) + 16 ≤ (input p k w).length := by
  rw [binary,Nat.pow_add]
  apply Nat.add_le_add_right
  apply Nat.mul_le_mul_left
  exact Nat.le_trans (Nat.mul_le_mul_right _ (reserve p 0 k)) (Nat.le_add_left ..)

end Rule30.ForwardLoom.Bobbin.Fifo.Quinary
