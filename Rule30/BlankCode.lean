import Rule30.BlankCodeRepeat
import Rule30.BlankCodeSelf

/-!
A blank word and any other word of the same width m ≥ 2 never form
an alphabet closed under m ordinary Rule 30 ticks. The hypothesis
ranges over all two-sided concatenations of the two words. It does
not extend to a compiler restricting which sequences may occur.
-/
namespace Rule30.BlankCode

variable {m n t : Nat} {w x y : Row} {b d : Int}

theorem choices (g : Gate) (z : g false false=false) (v : g false true=true) :
    Good g false ∨ Good g true ∨ g=Bool.or := by
  cases a : g true false
  · exact Or.inl ⟨z,v,a,fun e => by contradiction⟩
  cases e : g true true
  · exact Or.inr (Or.inl ⟨z,v,a,fun _ => e⟩)
  · right;right
    funext i j
    cases i <;> cases j <;> assumption

/-- No exact aligned binary emulation using 0^m and a distinct word. -/
theorem impossible (wide : 2≤m) (used : Used m w) : ¬Closed m w := by
  intro c
  obtain ⟨b,f⟩ := used.first
  obtain ⟨d,e⟩ := used.last
  rcases choices (gate m w d) (low _ _ _) (high f e c) with h|h|h
  · exact no_stripe f e c h
  · exact no_stripe f e c h
  apply no_self wide f
  intro x
  rw [e.output c,h]
  rfl

theorem exact (pos : 0<m) (used : Used m w) : Closed m w ↔ m=1 := by
  constructor
  · intro c
    by_cases h : m=1
    · exact h
    · exact False.elim (impossible (by omega) used c)
  intro h
  subst m
  obtain ⟨b,l,r,on⟩ := used
  rw [show b=0 by omega] at on
  have same (x : Row) : code 1 w x=x := by
    funext j
    simp [code,on]
  intro x
  exact ⟨step x,by rw [same,same];rfl⟩

end Rule30.BlankCode
