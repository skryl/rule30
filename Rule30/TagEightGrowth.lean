import Rule30.TagEightHalving

namespace Rule30.TagEight

open Letter

/-- A D at the front launches a new group, or a pair of D letters
somewhere in the queue guarantees that at least one survives. -/
def live (v : Tape) : Prop :=
  (∃ w,v=D::w) ∨ ∃ u w,v=u++D::D::w

theorem firstD (w : Tape) : live (step rules (D::w)) := by
  cases w with
  | nil => exact .inl ⟨[D],rfl⟩
  | cons a v => exact .inr ⟨v,[D],rfl⟩

theorem keep {v : Tape} (h : live v) : live (step rules v) := by
  rcases h with ⟨w,rfl⟩ | ⟨u,w,rfl⟩
  · exact firstD w
  match u with
  | [] => exact firstD _
  | [a] => exact .inl ⟨w++rules a,rfl⟩
  | a::b::u =>
    refine .inr ⟨u,w++rules a,?_⟩
    simp only [List.cons_append,proper,List.append_assoc]

theorem grows {v : Tape} (h : live v) (k : Nat) : live (play rules v k) := by
  induction k with
  | zero => exact h
  | succ k ih => exact keep ih

theorem survives {v : Tape} (h : live v) : ¬stops rules v := by
  rintro ⟨k,u⟩
  have q := grows h k
  rw [u] at q
  simp [live] at q

theorem moreD (n : Nat) :
    play rules [D,D] n=List.replicate (n+2) D := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [play,ih,List.replicate_succ,List.replicate_succ,proper]
    change List.replicate n D++[D,D,D]=List.replicate (n+3) D
    rw [back D (n+2),back D (n+1),back D n]
    simp

theorem shrink (n : Nat) : step rules (List.replicate (n+1) A)=List.replicate n A := by
  rw [List.replicate_succ,step,rules,←back,List.replicate_succ]
  rfl

theorem empties (n : Nat) : play rules (List.replicate n A) n=[] := by
  induction n with
  | zero => rfl
  | succ n ih => rw [start,shrink,ih]

theorem parity (n : Nat) (b : Bool) :
    stops rules (input (2*n+1) b) ↔ b=true := by
  rw [later rules _ (n+1),odd]
  cases b
  · exact iff_of_false (survives (.inl ⟨_,rfl⟩)) (by decide)
  exact iff_of_true ⟨_,empties (n+2)⟩ rfl

theorem half (n : Nat) (b : Bool) :
    stops rules (input (2*n) b) ↔ stops rules (input n (!b)) := by
  rw [later rules (input (2*n) b) (n+1),even]

end Rule30.TagEight
