import Rule30.ForwardLoomStrikeTrace

/-! Two different equal-length frame inputs first disagree in
a digit separated from every other differing digit by at least
six binary places. This excludes false parses even at addresses
which are not multiples of three. -/
namespace Rule30.SparseTag.Strike
open Rotor.Front.Pair.Compass.Queue renaming body → digit, append → concatenate

def Gap (k x y : Nat) := x%2^(k+6)=(y+2^k)%2^(k+6)

theorem Gap.add {x y k : Nat} (h : Gap k x y) (a : Nat) : Gap k (x+a) (y+a) := by
  rw [Gap,Nat.add_right_comm y a,←Nat.mod_add_mod,←Nat.mod_add_mod (y+2^k)]
  rw [Gap] at h
  rw [h]

theorem Gap.scale {x y k : Nat} (h : Gap k x y) (a : Nat) : Gap (a+k) (2^a*x) (2^a*y) := by
  rw [Gap,Nat.add_assoc a,Nat.pow_add,Nat.pow_add 2 a k,←Nat.mul_add,
    Nat.mul_mod_mul_left,Nat.mul_mod_mul_left]
  exact congrArg _ h

theorem Gap.frame {x y k : Nat} (h : Gap k x y) (l : k+6≤42) (s t : Nat) :
    Gap k (x+2^42*s) (y+2^42*t) := by
  obtain ⟨b,e⟩ := Nat.pow_dvd_pow 2 l
  rw [Gap,Nat.add_right_comm y,e,Nat.mul_assoc,Nat.mul_assoc,
    Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left]
  exact h

private theorem Gap.prefix {x y k : Nat} (h : Gap k x y) (d : Nat) :
    Gap (42+k) (d+2^42*x) (d+2^42*y) := by
  rw [Nat.add_comm d (2^42*x),Nat.add_comm d (2^42*y)]
  exact (h.scale 42).add d

private theorem one (x y : Token) (h : x≠y) :
    ∃ k,k+6≤42 ∧ (Gap k (digit (frame x)) (digit (frame y)) ∨
      Gap k (digit (frame y)) (digit (frame x))) := by
  cases x with
  | none =>
    cases y with
    | none => exact False.elim (h rfl)
    | some b =>
      cases b
      · exact ⟨4,by decide,by unfold Gap;decide +kernel⟩
      exact ⟨22,by decide,by unfold Gap;decide +kernel⟩
  | some a =>
    cases y with
    | none =>
      cases a
      · exact ⟨4,by decide,by unfold Gap;decide +kernel⟩
      exact ⟨22,by decide,by unfold Gap;decide +kernel⟩
    | some b =>
      cases a <;> cases b <;> first | exact False.elim (h rfl) | exact ⟨4,by decide,by unfold Gap;decide +kernel⟩

theorem distinct (xs ys : Line) (l : xs.length=ys.length) (e : xs≠ys) :
    ∃ k,k+6≤42*xs.length ∧
      (Gap k (digit (inputs xs)) (digit (inputs ys)) ∨
       Gap k (digit (inputs ys)) (digit (inputs xs))) := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons x xs ih =>
    cases ys with
    | nil => simp at l
    | cons y ys =>
      have f (b : Token) (t : Line) :
          digit (inputs (b::t))=digit (frame b)+2^42*digit (inputs t) := by
        rw [show inputs (b::t)=frame b++inputs t from rfl,concatenate]
        cases b with
        | none => rfl
        | some b => cases b <;> rfl
      rw [f,f,List.length_cons]
      by_cases g : x=y
      · subst y
        obtain ⟨k,r,a|a⟩ := ih ys (by simpa using l) (fun q => e (by rw [q]))
        · exact ⟨42+k,by omega,.inl (a.prefix (digit (frame x)))⟩
        exact ⟨42+k,by omega,.inr (a.prefix (digit (frame x)))⟩
      obtain ⟨k,r,a|a⟩ := one x y g
      · exact ⟨k,by omega,.inl (a.frame r ..)⟩
      exact ⟨k,by omega,.inr (a.frame r ..)⟩

end Rule30.SparseTag.Strike
