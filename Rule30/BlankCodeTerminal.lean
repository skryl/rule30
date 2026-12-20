import Rule30.BlankCodeUnique

/-!
Every seed that exceeds the baseline age is, up to translation,
one of two explicit words. The two families have different
endpoints. This additionally gives uniqueness at the sharp cutoff.
-/
namespace Rule30.BlankCode

variable {m n t : Nat} {w x y : Row} {b d : Int}

variable {s : Row} {c i : Int} {h u v : Nat}
open Center
open Center.Reverse (word short)

variable {S : Int → Prop} {r l : Int}

namespace PairWord

theorem realize {w : Nat} (f : Whole x b c) (age : 17≤t)
    (v : (fun j => x (b+j))=y) (a : 0<m) (p : w<2^m)
    (g : (m:Int)+2*(↑t-7)≤i) (h : ∀r, run y 7 (-7+r)=pattern w i r) :
    Repeated (run x t) (b-↑t) := by
  apply (Repeated.schedule f.first f.finite.steady age).mpr
  refine separated (i:=i) a p (by omega) ?_
  intro r
  rw [show b-7+r=b+(-7+r) by omega,←shift,v,h]

/-- Exactly the two families (100)^n11 and (101110)^n11000001110011001
survive beyond the baseline 2t ≤ B at age t ≥ 17. -/
theorem classify (f : Whole x b c) (age : 17≤t) (late : c-b+1<2*(t:Int)) :
    Repeated (run x t) (b-↑t) ↔
      (∃n : Nat, c-b+1=3*↑n+2 ∧ (fun j => x (b+j))=Equality.seed n ∧ 2*(t:Int)≤c-b+5) ∨
      (∃n : Nat, c-b+1=6*↑n+17 ∧ (fun j => x (b+j))=second n ∧ 2*(t:Int)≤c-b+3) := by
  refine ⟨possible f age late,?_⟩
  rintro (⟨n,l,h,g⟩|⟨n,l,h,g⟩)
  · exact realize f age h (m:=12) (by decide) (by decide) (by omega)
      (firstSeven (n:=n) (by omega))
  exact realize f age h (m:=13) (by decide) (by decide) (by omega)
    (secondSeven (n:=n) (by omega))

theorem optimal (f : Whole x b c) (age : 17≤t) (l : c-b+3<2*(t:Int)) :
    Repeated (run x t) (b-↑t) ↔
      (c-b+1)%3=2 ∧ (fun j => x (b+j))=Equality.seed ((c-b+1).toNat/3) ∧ 2*(t:Int)≤c-b+5 := by
  rw [classify f age (by omega)]
  constructor
  · rintro (⟨n,h,e,g⟩|⟨n,h,e,g⟩)
    · exact ⟨by omega,by rwa [show (c-b+1).toNat/3=n by omega],g⟩
    omega
  rintro ⟨h,e,g⟩
  exact Or.inl ⟨_,by omega,e,g⟩

end PairWord

end Rule30.BlankCode
