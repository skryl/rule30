import Rule30.QuickIslandsGroveStep

/-! At phase zero the list is copied literally. At phase five
a toggle emits five zeros and a test emits a final one. -/
namespace Rule30.Quick.Islands.Grove

def stem : Nat → Tape
  | 0 => []
  | n+1 => H++stem n

def flags : Data → Tape
  | [] => []
  | a::w => flag a++flags w

def writes : Data → Tape
  | [] => []
  | a::w => out a++writes w

theorem plus (n m : Nat) : stem (n+m)=stem n++stem m := by
  induction n with
  | zero => rw [Nat.zero_add];rfl
  | succ n ih => rw [Nat.succ_add,stem,ih,stem,List.append_assoc]

theorem stem_length (n : Nat) : (stem n).length=5*n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [stem,List.length_append,ih];change 5+_=5*(n+1);omega

theorem flags_length (w : Data) : (flags w).length=10*w.length := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    have h : (flag a).length=10 := by cases a <;> rfl
    rw [flags,List.length_append,h,ih,List.length_cons];omega

theorem grow (p : Nat) (l : p=0 ∨ p=5) (y : Tape) :
    Safe (cfg p (H++H++y)) 10 (cfg p (y++stem 3)) := by
  rcases l with rfl|rfl
  · exact read 0 (H++H) y (by decide +kernel)
  exact read 5 (H++H) y (by decide +kernel)

theorem shift (y : Tape) :
    Safe (cfg 0 (H++y)) 5 (cfg 5 (y++stem 3)) :=
  read 0 H y (by decide +kernel)

theorem clone (a : Letter) (y : Tape) :
    Safe (cfg 0 (flag a++y)) 10 (cfg 0 (y++flag a)) := by
  cases a <;> exact read 0 _ y (by decide +kernel)

theorem convert (a : Letter) (y : Tape) :
    Safe (cfg 5 (flag a++y)) 10 (cfg 5 (y++out a)) := by
  cases a <;> exact read 5 _ y (by decide +kernel)

theorem consume (p : Nat) (l : p=0 ∨ p=5) (n : Nat) (y : Tape) :
    Safe (cfg p (stem (2*n)++y)) (10*n) (cfg p (y++stem (3*n))) := by
  induction n generalizing y with
  | zero => simp [stem,Safe.refl]
  | succ n ih =>
    rw [show 2*(n+1)=2*n+1+1 by omega,stem,stem,
        show 10*(n+1)=10+10*n by omega,show 3*(n+1)=3+3*n by omega,plus]
    have a := grow p l (stem (2*n)++y)
    rw [List.append_assoc (stem (2*n))] at a
    have q := a.trans (ih (y++stem 3))
    simpa only [List.append_assoc] using q

theorem copy (w : Data) (y : Tape) :
    Safe (cfg 0 (flags w++y)) (10*w.length) (cfg 0 (y++flags w)) := by
  induction w generalizing y with
  | nil => simp [flags,Safe.refl]
  | cons a w ih =>
    have h := clone a (flags w++y)
    rw [List.append_assoc (flags w)] at h
    have q := h.trans (ih (y++flag a))
    rw [List.length_cons,show 10*(w.length+1)=10+10*w.length by omega,flags]
    simpa only [List.append_assoc] using q

theorem interpret (w : Data) (y : Tape) :
    Safe (cfg 5 (flags w++y)) (10*w.length) (cfg 5 (y++writes w)) := by
  induction w generalizing y with
  | nil => simp [flags,writes,Safe.refl]
  | cons a w ih =>
    have h := convert a (flags w++y)
    rw [List.append_assoc (flags w)] at h
    have q := h.trans (ih (y++out a))
    rw [List.length_cons,show 10*(w.length+1)=10+10*w.length by omega,flags,writes]
    simpa only [List.append_assoc] using q

theorem sweep (n : Nat) (w : Data) :
    Safe (cfg 0 (stem (2*n)++flags w)) (10*(n+w.length))
      (cfg 0 (stem (3*n)++flags w)) := by
  rw [Nat.mul_add]
  exact (consume 0 (.inl rfl) n _).trans (copy w _)

end Rule30.Quick.Islands.Grove
