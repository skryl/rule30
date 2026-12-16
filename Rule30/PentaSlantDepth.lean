import Rule30.PentaSlantAlarm

/-! The source comparison can require arbitrarily many sweeps of
generated data, on both outcomes, even after the field lengths are
fixed. No such sweep count enters the physical test. -/
namespace Rule30.Penta.Slant
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false

def age (w : Word) : Nat → Nat
  | 0 => 0
  | j+1 => age w j+(tape w (age w j)).length

theorem alternating (x : Bool) (a : Nat) : (alt x a).length=a := by
  induction a generalizing x with
  | zero => rfl
  | succ a ih => rw [alt,List.length_cons,ih]

theorem tally (w : Word) (k : Nat) : (highs k w).length=w.count true := by
  induction w generalizing k with
  | nil => rfl
  | cons b w ih =>
    cases b <;> simp [highs,List.count_cons,ih]

theorem sequence (u v : Word) (j : Nat) :
    let w := input u v
    ∃ x a b, Present w (age w j) (phase (a+b)) (runs x a b) ∧
      2*u.count true<2^j*(a+1) ∧ 2*v.count true<2^j*(b+1) := by
  induction j with
  | zero => exact ⟨_,_,_,initial u v,by simp,by simp⟩
  | succ j ih =>
    obtain ⟨x,a,b,e,h,g⟩ := ih
    have l : a+1≤2*(left x a+1) := by unfold left kept;omega
    have r : b+1≤2*(right x a b+1) := by unfold right kept;omega
    refine ⟨_,_,_,e.next (move x a b),?_,?_⟩
    · rw [Nat.pow_succ,Nat.mul_assoc];exact Nat.lt_of_lt_of_le h (Nat.mul_le_mul_left _ l)
    rw [Nat.pow_succ,Nat.mul_assoc];exact Nat.lt_of_lt_of_le g (Nat.mul_le_mul_left _ r)

theorem live (u v : Word) (j : Nat) (l : 2^j≤2*(u.length+1)) :
    let w := word u v
    2≤(tape w (age w j)).count true ∧ age w j<age w (j+1) := by
  obtain ⟨x,a,b,e,h,g⟩ := sequence (pad u.length u) (pad u.length v) j
  rw [score] at h g
  have p : 0<a := by
    apply Classical.byContradiction;intro z
    rw [show a=0 by omega,Nat.zero_add,Nat.mul_one] at h
    omega
  have q : 0<b := by
    apply Classical.byContradiction;intro z
    rw [show b=0 by omega,Nat.zero_add,Nat.mul_one] at g
    omega
  have z : 2≤(tape (word u v) (age (word u v) j)).count true := by
    rw [←tally _ (age (word u v) j),word,e.2,runs,List.length_append,alternating,alternating]
    omega
  refine ⟨z,?_⟩
  have d := short (tape (word u v) (age (word u v) j))
  rw [age]
  omega

theorem deep (n : Nat) :
    ∃u v : Word, u.length=v.length ∧ drains (word u v) ∧ Returns (word v u) ∧
      ∀j≤n, 2≤(tape (word u v) (age (word u v) j)).count true ∧
             2≤(tape (word v u) (age (word v u) j)).count true := by
  let u := List.replicate (2^n) false
  let v := List.replicate (2^n) true
  have a : (u : Word).length=2^n := List.length_replicate
  have b : (v : Word).length=2^n := List.length_replicate
  have g : (u : Word).count true<(v : Word).count true := by
    simp [u,v,List.count_replicate]
    exact Nat.pow_pos (by decide)
  refine ⟨u,v,a.trans b.symm,(padded _ _).mpr g,?_,?_⟩
  · rw [←repeated,fixed,padded];omega
  intro j l
  have h := Nat.pow_le_pow_right (by decide : 0<2) l
  exact ⟨(live u v j (by omega)).1,(live v u j (by omega)).1⟩

end Rule30.Penta.Slant
