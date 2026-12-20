import Rule30.LampStopBorrowSignedRead

/-!
The same direction bit both changes the operand and changes the
polarity of the result. The wire values satisfy addition or
subtraction modulo the word size. The outgoing carry distinguishes
the appropriate endpoint of the represented interval.
-/
namespace Rule30.LampStop.Borrow.Signed
open Diagonal (Digit)
open Diagonal.Packets (readAt)
open Triple (trim line advance process follow trimmed route partial_line)
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 4500

theorem direct (w : List Bool) : operand false w=w := by simp [operand]

theorem inverted (w : List Bool) :
    number (operand true w)+number w+1=2^w.length := by
  induction w with
  | nil => rfl
  | cons q w ih =>
    change number ((q ^^ true)::operand true w)+number (q::w)+1=_
    rw [number,number,List.length_cons,Nat.pow_succ]
    cases q <;> simp <;> omega

theorem subtract (h : Bool) (w : List Bool) :
    number (output false h w)+h.toNat=number w+2^w.length*(flag false h w).toNat := by
  rw [output,direct,direct,flag,direct,debit]

theorem add (h : Bool) (w : List Bool) :
    number (output true h w)+2^w.length*(flag true h w).toNat=number w+h.toNat := by
  have a := inverted w
  have b := debit h (operand true w)
  have c := inverted (result h (operand true w))
  rw [operand_length] at b
  rw [result_length,operand_length] at c
  rw [output,flag]
  omega

theorem endpoint (g h : Bool) (w : List Bool) :
    flag g h w=true ↔ h=true ∧ (if g then number w+1=2^w.length else number w=0) := by
  rw [flag,underflow]
  cases g with
  | false => rw [direct];rfl
  | true =>
    have := inverted w
    simp only [if_true];apply and_congr_right;intro _;omega

theorem identity (g : Bool) (w : List Bool) : output g false w=w := by
  simp [output,no_borrow,operand,Function.comp_def]

end Rule30.LampStop.Borrow.Signed
