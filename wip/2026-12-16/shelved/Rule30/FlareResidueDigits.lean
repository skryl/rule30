import Rule30.FlareResidueAdvance

namespace Rule30.TagResidue

/-! A packed code for all cyclic tables. The top base-B digit B−1
is reserved for the end of the high-position list. -/
variable {p : CTS.Program} {s y : State p} {q r : Fin p.size} {xs ys : Tape p}
variable {i j k t n : Nat}

def width (p : CTS.Program) := p.size.log2+1
def base (p : CTS.Program) := 2^(width p)
def rank (p : CTS.Program) (i : Nat) := width p*i

theorem place (p : CTS.Program) (i : Nat) :
    2^(rank p i)=base p^i := Nat.pow_mul ..

theorem larger (p : CTS.Program) : p.size<base p := Nat.lt_log2_self

theorem big (p : CTS.Program) : 2≤base p := by
  have := larger p
  have := p.positive
  omega

theorem slot (r : Fin p.size) : r.val+2≤base p := by
  have := larger p
  omega

def digits : Tape p → Nat
  | [] => base p-1
  | a::v => a.val+base p*digits v

theorem lowerBound (v : Tape p) : base p-1≤digits v := by
  induction v with
  | nil => exact Nat.le_refl _
  | cons a v ih =>
    have := big p
    have h := Nat.mul_le_mul_left (base p) (show 1≤digits v by omega)
    rw [digits]
    omega

theorem firstSlot (a : Fin p.size) (x : Nat) :
    (a.val+base p*x)%base p=a.val :=
  (Nat.add_mul_mod_self_left ..).trans (Nat.mod_eq_of_lt (Nat.lt_trans a.isLt (larger p)))

theorem lastSlot (p : CTS.Program) :
    (base p-1)%base p=base p-1 := Nat.mod_eq_of_lt (by have := big p;omega)


theorem splitDigit {a b : Nat} (e : q.val+base p*a=r.val+base p*b) :
    q=r ∧ a=b := by
  have h := congrArg (fun z=>z%base p) e
  dsimp only at h
  rw [firstSlot,firstSlot] at h
  have := big p
  exact ⟨Fin.ext h,Nat.eq_of_mul_eq_mul_left (by omega : 0<base p) (by omega)⟩

theorem uniqueDigits (xs ys : Tape p) (e : digits xs=digits ys) : xs=ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons b ys =>
      have h := congrArg (fun z=>z%base p) e
      dsimp only [digits] at h
      rw [lastSlot,firstSlot] at h
      have := slot b
      omega
  | cons a xs ih =>
    cases ys with
    | nil =>
      have h := congrArg (fun z=>z%base p) e
      dsimp only [digits] at h
      rw [firstSlot,lastSlot] at h
      have := slot a
      omega
    | cons b ys =>
      rw [digits,digits] at e
      obtain ⟨rfl,g⟩ := splitDigit e
      rw [ih ys g]

def extra (v : Tape p) := digits v-(base p-1)

theorem extend (xs ys : Tape p) :
    digits (xs++ys)=digits xs+base p^xs.length*extra ys := by
  induction xs with
  | nil =>
    simp only [List.nil_append,digits,List.length_nil,Nat.pow_zero,Nat.one_mul]
    exact (Nat.add_sub_of_le (lowerBound ys)).symm
  | cons a xs ih =>
    rw [List.cons_append,List.length_cons,digits,ih,Nat.mul_add,digits,Nat.pow_succ',
      Nat.mul_assoc,Nat.add_assoc]


end Rule30.TagResidue
