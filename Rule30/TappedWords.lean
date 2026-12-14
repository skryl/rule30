import Rule30.TappedWalk

/-!
A stream with the j-th bit complementing every 2^j increments
is a triangular permutation of the finite binary words at every width.
The inverse reads each desired bit once, in order.
-/
namespace Rule30.Ruler.Tapped.Flow

abbrev Bits := Nat → Nat → Bool

def Digital (f : Bits) := ∀ i k, f (k+2^i) i = ! f k i

def bit (w : List Bool) (i : Nat) := w[i]?.getD false

def word (g : Nat → Bool) (n : Nat) := List.ofFn fun i : Fin n => g i.val

theorem bit_word (g : Nat → Bool) {n i : Nat} (h : i<n) :
    bit (word g n) i=g i := by simp [bit,word,h]

def dial (f : Bits) (w : List Bool) : Nat → Nat
  | 0 => 0
  | n+1 =>
    let k := dial f w n
    if f k n=bit w n then k else k+2^n

theorem small (f : Bits) (w : List Bool) (n : Nat) :
    dial f w n < 2^n := by
  induction n with
  | zero => simp [dial,Nat.mod_one]
  | succ n ih =>
    rw [dial,Nat.pow_succ]
    split <;> omega

namespace Digital
variable {f : Bits} (h : Digital f)
include h

theorem stable {i n : Nat} (lt : i<n) (k m : Nat) :
    f (k+2^n*m) i=f k i := by
  obtain ⟨l,e⟩ := Nat.pow_dvd_pow 2 lt
  rw [e,Nat.mul_assoc]
  generalize l*m=r
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Nat.mul_succ,← Nat.add_assoc,Nat.pow_succ,
      Nat.mul_two,← Nat.add_assoc,h,h,Bool.not_not]
    rw [Nat.pow_succ,Nat.mul_two] at ih
    exact ih

theorem reduced {i n : Nat} (lt : i<n) (k : Nat) :
    f (k%2^n) i=f k i := by
  have t := h.stable lt (k%2^n) (k/2^n)
  rw [Nat.mod_add_div] at t
  exact t.symm

theorem reads (w : List Bool) (n : Nat) :
    ∀ i<n, f (dial f w n) i=bit w i := by
  induction n with
  | zero => intro i hi;omega
  | succ n ih =>
    intro i hi
    rw [dial]
    by_cases lt : i<n
    · split
      · exact ih i lt
      rw [show dial f w n+2^n=dial f w n+2^n*1 by simp,h.stable lt,ih i lt]
    obtain rfl : i=n := by omega
    split
    · assumption
    rename_i ne
    rw [h,Bool.eq_not_of_ne ne,Bool.not_not]

omit h in
private theorem split_mod (k p : Nat) (pos : 0<p) :
    k%(p*2)=k%p ∨ k%(p*2)=k%p+p := by
  have lt := Nat.mod_lt k (show p*2>0 by omega)
  have a := Nat.mod_mul_right_mod k p 2
  by_cases sm : k%(p*2)<p
  · rw [Nat.mod_eq_of_lt sm] at a
    exact Or.inl a
  rw [Nat.mod_eq_sub_mod (by omega : k%(p*2)≥p),
    Nat.mod_eq_of_lt (by omega : k%(p*2)-p<p)] at a
  omega

theorem inverse (w : List Bool) (k n : Nat) (m : ∀ i<n, f k i=bit w i) :
    dial f w n=k%2^n := by
  induction n with
  | zero => simp [dial,Nat.mod_one]
  | succ n ih =>
    have red := h.reduced (Nat.lt_succ_self n) k
    rw [m n (by omega),Nat.pow_succ] at red
    rw [dial,ih (fun i lt => m i (by omega)),Nat.pow_succ]
    rcases split_mod k (2^n) (Nat.pow_pos (by decide)) with r|r
    · rw [r] at red ⊢
      simp [red]
    rw [r,h] at red
    have ne : f (k%2^n) n ≠ bit w n := by
      intro eq
      rw [eq] at red
      exact (Bool.not_eq_self _).mp red
    simp [ne,r]

theorem prefix_mod (x y n : Nat) :
    (∀ i<n, f x i=f y i) ↔ x%2^n=y%2^n := by
  constructor
  · intro p
    have e : ∀ i<n, f y i=bit (word (f y) n) i := fun i lt => (bit_word _ lt).symm
    exact (h.inverse _ x n (fun i lt => (p i lt).trans (e i lt))).symm.trans
      (h.inverse _ y n e)
  intro e i lt
  rw [← h.reduced lt x,← h.reduced lt y,e]

end Digital
end Rule30.Ruler.Tapped.Flow
