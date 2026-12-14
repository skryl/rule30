import Rule30.TransitPanelCheck

/-!
Each lane of total is the XOR of the earlier entries of that lane.
Doubling the segment length fifteen times suffices for 22,016 ticks.
-/
namespace Rule30.Transit.Panel.Packed
open Plan.Packed (ones_bit)

def bit (w r t : Nat) := w.testBit (32*t+r)

variable {r t i : Nat}

private def diff (w k : Nat) := w ^^^ (w <<< k)

private theorem commute (w k j : Nat) : diff (diff w k) j=diff (diff w j) k := by
  simp only [diff,Nat.shiftLeft_xor_distrib,← Nat.shiftLeft_add,
    show j+k=k+j by omega,← Nat.xor_assoc]
  rw [Nat.xor_assoc w (w <<< k),Nat.xor_comm (w <<< k),← Nat.xor_assoc]

private theorem square (w k : Nat) : diff (diff w k) k=diff w (k+k) := by
  simp only [diff,Nat.shiftLeft_xor_distrib,← Nat.shiftLeft_add,
    ← Nat.xor_assoc,Nat.xor_assoc w (w <<< k) (w <<< k),Nat.xor_self,Nat.xor_zero]

private theorem clip (w k : Nat) (hi : i<32*ticks) :
    (diff (w &&& mask) k).testBit i=(diff w k).testBit i := by
  simp only [diff,mask,Nat.testBit_xor,Nat.testBit_shiftLeft,Nat.testBit_and,
    ones_bit,decide_eq_true hi,decide_eq_true (show i-k<32*ticks by omega),Bool.and_true]

private theorem scan_diff (w n : Nat) (hi : i<32*ticks) :
    (diff (scan w n) 32).testBit i=(diff w (32*2^n)).testBit i := by
  induction n generalizing i with
  | zero => exact clip _ _ hi
  | succ n ih =>
    change (diff (diff (scan w n) (32*2^n) &&& mask) 32).testBit i=_
    rw [clip _ _ hi,commute,Nat.pow_succ,← Nat.mul_assoc,Nat.mul_two,← square]
    unfold diff
    rw [Nat.testBit_xor,Nat.testBit_shiftLeft,Nat.testBit_xor (w ^^^ _) ((w ^^^ _) <<< _),
      Nat.testBit_shiftLeft]
    unfold diff at ih
    rw [ih hi,ih (show i-32*2^n<32*ticks by omega)]

theorem total_zero (w : Nat) (hr : r<32) : bit (total w) r 0=false := by
  simp [bit,total,Nat.testBit_and,Nat.testBit_shiftLeft,Nat.not_le.mpr hr]

theorem total_step (w : Nat) (hr : r<32) (ht : t+1<ticks) :
    bit (total w) r (t+1)=(bit (total w) r t ^^ bit w r t) := by
  have lo : 32*t+r<32*ticks := by omega
  have h := scan_diff w 15 lo
  rw [diff,diff,Nat.testBit_xor,Nat.testBit_xor,
    Nat.testBit_shiftLeft _ (i:=32*2^15),
    decide_eq_false (show ¬32*t+r≥32*2^15 by unfold ticks at lo;omega),
    Bool.false_and,Bool.xor_false] at h
  unfold bit total mask
  rw [Nat.testBit_and,Nat.testBit_and,ones_bit,ones_bit,
    decide_eq_true (show 32*(t+1)+r<32*ticks by omega),decide_eq_true lo,
    Bool.and_true,Bool.and_true,Nat.testBit_shiftLeft,
    decide_eq_true (show 32*(t+1)+r≥32 by omega),Bool.true_and,
    show 32*(t+1)+r-32=32*t+r by omega,← h]
  exact (show ∀ u v : Bool, u=(v ^^ (u ^^ v)) by decide) _ _

theorem invert_bit (w : Nat) (a : Bool) (hr : r<32) (ht : t<ticks) :
    bit (invert w a) r t=(a ^^ bit w r t) := by
  cases a <;> simp [bit,invert,mask,Nat.testBit_xor,show 32*t+r<32*ticks by omega]

theorem accept_bit {w : Nat} {a : Bool} (hr : r<32) (ht : t<ticks)
    (h : bit (accept w a) r t=true) : bit w r t=a := by
  rw [accept,invert_bit _ _ hr ht] at h
  cases a <;> simpa using h

end Rule30.Transit.Panel.Packed
