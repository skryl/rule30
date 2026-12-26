import Rule30.SuccinctCode

/-! A substitution into the actual nested-repetition syntax. The size bound measures the encoded bits, including all repetition counts. -/
namespace Rule30.Succinct.Charge.Check.Compact
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 5300

/-- Substitute a finite block for each literal, then reverse the tape
into increasing site order. Each input repetition produces exactly
one output repetition with the original count. -/
def substitute (f : Bool → List Bool) : Word → Word
  | .lit v => .lit (v.flatMap f).reverse
  | .join u v => .join (substitute f v) (substitute f u)
  | .copies n v => .copies n (substitute f v)

theorem duplicate (f : Bool → List Bool) (v : List Bool) (n : Nat) :
    ((List.replicate n v).flatten.flatMap f).reverse=
      (List.replicate n (v.flatMap f).reverse).flatten := by
  induction n with
  | zero => rfl
  | succ n ih =>
    conv => lhs; rw [List.replicate_succ,List.flatten_cons,List.flatMap_append,
      List.reverse_append,ih]
    rw [List.replicate_succ',List.flatten_append,List.flatten_singleton]

theorem reverse (f : Bool → List Bool) (w : Word) :
    (substitute f w).expand=(w.expand.flatMap f).reverse := by
  induction w with
  | lit v => rfl
  | join u v a b => rw [substitute,Word.expand,Word.expand,a,b,List.flatMap_append,List.reverse_append]
  | copies n v h => rw [substitute,Word.expand,Word.expand,h,duplicate]

theorem names (v : List Bool) : (Word.lit v).code.length≤3*v.length+5 := by
  have l := Nat.log2_le_self v.length
  rw [Word.code,List.length_cons,List.length_cons,List.length_append,number_length]
  omega

theorem flatSize (f : Bool → List Bool) (d : Nat) (a : ∀b,(f b).length=d)
    (v : List Bool) : (v.flatMap f).length=d*v.length := by
  induction v with
  | nil => simp
  | cons b v h =>
    rw [List.flatMap_cons,List.length_append,a,h,List.length_cons,Nat.mul_succ,Nat.add_comm]

theorem linear (f : Bool → List Bool) (a : ∀b,(f b).length=20735) (w : Word) :
    (substitute f w).code.length≤62205*w.code.length := by
  induction w with
  | lit v =>
    have g := names (v.flatMap f).reverse
    rw [List.length_reverse,flatSize f _ a] at g
    rw [substitute]
    conv => rhs; rw [Word.code,List.length_cons,List.length_cons,List.length_append]
    omega
  | join u v a b =>
    simp only [substitute,Word.code,List.length_cons,List.length_append]
    omega
  | copies n v h =>
    simp only [substitute,Word.code,List.length_cons,List.length_append]
    omega

end Rule30.Succinct.Charge.Check.Compact
