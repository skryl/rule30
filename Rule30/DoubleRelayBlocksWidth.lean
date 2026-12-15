import Rule30.DoubleRelayBlocksLayout

/-!
All slot dates are set by the input width. This includes every
header, the start of both transfers and the possible alarm.
-/
namespace Rule30.Two.Feedback.Five.Watch.Fold.Blocks
open Wire (Tape)
open Fixed (Bits)

def span : Nat → Nat → Nat
  | 0,_ => 0
  | w+1,j => 2+5*j+span w (2*j)

def width : Nat → Nat
  | 0 => 2
  | w+1 => span w 1+7+span w 1+5+width w

theorem spanEval (w j : Nat) : span w j+5*j=2*w+5*j*2^w := by
  induction w generalizing j with
  | zero => simp [span]
  | succ w ih =>
    have h := ih (2*j)
    rw [span,Nat.pow_succ]
    rw [show 5*(2*j)=2*(5*j) by omega,Nat.mul_assoc 2 (5*j)] at h
    rw [←Nat.mul_assoc (5*j) (2^w)]
    omega

theorem exactSize (w : Nat) : width w+8=10*2^w+2*w*w := by
  induction w with
  | zero => rfl
  | succ w ih =>
    have h := spanEval w 1
    rw [width,Nat.pow_succ,Nat.mul_succ 2,Nat.mul_succ (2*w+2),Nat.add_mul]
    omega

theorem stripeLength (op : Tape) (e : op.length=5) (bs : Bits) (j : Nat) :
    (stripe op bs j).length=span bs.length j := by
  induction bs generalizing j with
  | nil => rfl
  | cons b bs ih =>
    rw [stripe,List.length_append,copiesLength,e,ih,List.length_cons,span,
      show (header b).length=2 by rfl];omega

theorem length (bs : Bits) : (deck bs).length=width bs.length := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [deck,List.length_append,ih,List.length_cons,
      stripeLength unit (by rfl),stripeLength back (by rfl),
      show (header b).length=2 by rfl,show (tail b).length=5 by rfl,show back.length=5 by rfl]
    rw [width]

end Rule30.Two.Feedback.Five.Watch.Fold.Blocks
