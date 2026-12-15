import Rule30.DoubleRelayFrameOrder

/-!
Before the final frame, every bit supplies two equal-length
strips and one remainder frame. Size depends only on the
canonical binary width.
-/
namespace Rule30.Two.Feedback.Five.Watch.Fold.Frame
open Fixed (Bits)

def count (w : Nat) := 2*2^w-(w+1)
def width (w : Nat) := 11*count w
def size (w : Nat) := (Wire.site (width w) (width w)-7).toNat
def time (w : Nat) := Window.date (Wire.horizon (width w))

theorem strip (bs : Bits) (j : Nat) (l : 0<j) :
    (debit bs j).length+j=j*2^bs.length ∧
    (credit bs j).length=(debit bs j).length := by
  induction bs generalizing j with
  | nil => simp [debit,credit]
  | cons b bs ih =>
    obtain ⟨a,d⟩ := ih (2*j) (by omega)
    rw [debit,credit,List.length_append,List.length_replicate,List.length_cons,
      Nat.pow_succ,Nat.mul_comm (2^bs.length),←Nat.mul_assoc,Nat.mul_comm j 2]
    constructor
    · omega
    split
    · rename_i h
      subst bs
      simp [debit];omega
    simp only [List.length_append,List.length_replicate,d]

theorem exactCount (bs : Bits) : (plan bs).length+(bs.length+1)=2*2^bs.length := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    obtain ⟨a,d⟩ := strip bs 1 (by decide)
    rw [Nat.one_mul] at a
    rw [unfoldPlan,List.length_append,List.length_cons,List.length_append,List.length_cons,
      Nat.pow_succ]
    omega

theorem frames (bs : Bits) : (plan bs).length=count bs.length := by
  have := exactCount bs
  unfold count
  omega

theorem exactSize (bs : Bits) : (deck (plan bs)).length=width bs.length := by
  rw [length,frames];rfl

theorem cost (w : Nat) :
    ↑(size w)=Wire.site (width w) (width w)-7 ∧
    3*size w≤365*width w+456 ∧ 3*time w≤715*width w+939 := by
  have u : Wire.horizon (width w)=13*width w := rfl
  have r := Window.bounds (Wire.horizon (width w))
  have p := Window.pinLarge (Wire.horizon (width w))
  unfold size time Wire.site Window.center
  omega

theorem fixed (bs : Bits) :
    13*(deck (plan bs)).length=143*count bs.length ∧
    9*(deck (plan bs)).length=99*count bs.length := by
  rw [exactSize,width]
  omega

end Rule30.Two.Feedback.Five.Watch.Fold.Frame
