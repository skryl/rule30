import Rule30.CompassRingReturn

/-!
When an appendant changes the successor of the old last symbol,
only that last digit needs a different code. The entire prefix
below it remains in place. Its launch residue is a single positive
number d, independent of the appendant.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Ring
open Pulse (Word)

theorem suffixHead (u : Word) (b : Bool) (v : Word) :
    (u++b::v).head?=(u++[b]).head? := by
  cases u <;> rfl

theorem split (j : Nat) (u : Word) (b : Bool) :
    ∃ d, scale j≤d ∧ d≤scale (j+u.length) ∧
      ∀ v, launch j (u++b::v)=scale (j+u.length)*body (b::v)+d := by
  induction u generalizing j with
  | nil =>
    refine ⟨scale j,Nat.le_refl _,Nat.le_refl _,?_⟩
    intro v
    rw [List.nil_append,launch,Nat.mul_succ];rfl
  | cons a u ih =>
    obtain ⟨d,l,h,e⟩ := ih (j+1)
    let c := skip j a (u++[b])
    have z : c+scale j≤scale (j+1) := by
      have := digits a (u++[b]).head?
      rw [stepScale]
      unfold c skip
      rw [←Nat.mul_succ]
      exact Nat.mul_le_mul_left _ (by omega)
    rw [List.length_cons,show j+(u.length+1)=j+1+u.length by omega]
    refine ⟨d-c,by omega,by omega,?_⟩
    intro v
    rw [List.cons_append]
    have f := (skipped j a (u++b::v)).2.2
    rw [e,skip,suffixHead] at f
    change launch j (a::(u++b::v))+c=_ at f
    omega

theorem heavy (b : Bool) (v : Word) : 198≤body (b::v) := large (by simp)

theorem weight (b : Bool) : body (b::[])=202+2*b.toNat := by cases b <;> rfl

theorem grows (b : Bool) {v : Word} (a : v≠[]) : 208≤body (b::v) := by
  have := large a
  have := digits b v.head?
  rw [body];omega

theorem final (w : Word) (h : w≠[]) : ∃ u b, w=u++[b] := by
  induction w with
  | nil => contradiction
  | cons a w ih =>
    by_cases z : w=[]
    · exact ⟨[],a,by rw [z,List.nil_append]⟩
    obtain ⟨u,b,rfl⟩ := ih z
    exact ⟨a::u,b,rfl⟩

end Rule30.Rotor.Front.Pair.Compass.Ring
