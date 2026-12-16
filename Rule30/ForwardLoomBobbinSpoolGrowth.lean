import Rule30.ForwardLoomBobbinSpoolReply

/-! The newly issued child and all older right data are retained.
Changing the reported residue from 0 to 4 adds a whole lineage:
after k+1 returns the length difference is at least 2^k. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Spool

def expand (v : Tape) := v.flatMap (grow true)
def family (v : Tape) : Nat → Tape
  | 0 => v
  | n+1 => expand (family v n)

variable {u v : Tape}

theorem lengthen (h : safe true v) : 2*v.length≤(expand v).length := by
  induction v with
  | nil => decide
  | cons r w ih =>
    rw [safe,List.all_cons,Bool.and_eq_true] at h
    have t : 2≤(grow true r).length :=
      (by decide : ∀a : Digit,allowed true a=true → 2≤(grow true a).length) _ h.1
    have u := ih h.2
    rw [expand,List.flatMap_cons,List.length_append,List.length_cons,←expand]
    omega

theorem side (h : safe true v) (n : Nat) :
    safe true (family v n) ∧ 2^n*v.length≤(family v n).length := by
  induction n with
  | zero => exact ⟨h,by rw [Nat.pow_zero,Nat.one_mul];exact Nat.le_refl _⟩
  | succ n ih =>
    rw [family,Nat.pow_succ,Nat.mul_comm (2^n),Nat.mul_assoc]
    exact ⟨(expanded ih.1).2.2,Nat.le_trans (Nat.mul_le_mul_left _ ih.2) (lengthen ih.1)⟩

theorem growingSize (h : safe true v) (n : Nat) :
    2^n*(v.length+1)≤(eastAt v n).length+1 := by
  induction n with
  | zero => rw [Nat.pow_zero,Nat.one_mul];exact Nat.le_refl _
  | succ n ih =>
    have z := lengthen (current (u:=[]) rfl h n).2.2
    rw [eastAt,east,List.length_cons,←expand,Nat.pow_succ,
      Nat.mul_comm (2^n),Nat.mul_assoc]
    omega

theorem append (v w : Tape) (n : Nat) :
    family (v++w) n=family v n++family w n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [family,ih,family,family,expand,expand,expand,List.flatMap_append]

theorem inherit (v w : Tape) (n : Nat) :
    eastAt (v++w) n=eastAt v n++family w n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [eastAt,ih,eastAt,family,east,east,expand,List.flatMap_append]
    rfl

theorem first (v : Tape) (n : Nat) :
    family v (n+1)=family (expand v) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [family,ih,family]

theorem gained (n : Nat) :
    family [4] (n+1)=family [0] (n+1)++family [4] n := by
  rw [first,first [0],show expand [4]=expand [0]++[4] by rfl,append]

theorem larger (w : Tape) (n : Nat) :
    (eastAt (0::w) (n+1)).length+2^n≤(eastAt (4::w) (n+1)).length := by
  have a := (side (v:=[4]) rfl n).2
  rw [List.length_cons,List.length_nil,Nat.mul_one] at a
  rw [show 0::w=[0]++w by rfl,show 4::w=[4]++w by rfl,inherit,inherit,
    show eastAt [0] (n+1)=eastAt [] (n+1)++family [0] (n+1) from inherit [] [0] _,
    show eastAt [4] (n+1)=eastAt [] (n+1)++family [4] (n+1) from inherit [] [4] _,gained]
  simp only [List.length_append]
  omega

end Rule30.ForwardLoom.Bobbin.Fifo.Spool
