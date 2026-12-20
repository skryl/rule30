import Rule30.BlankCodeTwins
import Rule30.BlankCodeResidue

/-!
The last occupied site in an admissible 13-bit word determines
the initial span modulo three. Both cases give the same residue.
-/
namespace Rule30.BlankCode

variable {m n t : Nat} {w x y : Row} {b d : Int}

variable {s : Row} {c i : Int} {h u v : Nat}
open Center
open Center.Reverse (word short)

variable {S : Int → Prop} {r l : Int}


theorem Back.digits {g : Nat} (a : Last 13 (fromEdge y b) d)
    (p : Back.passes (word y b 13) g) :
    (word y b 13=2939 ∧ d=11 ∧ g%3=0) ∨
    (word y b 13=7291 ∧ d=12 ∧ g%6=5) := by
  have hi := a.hi
  have v := word_bit y b (show 12<13 by decide)
  have u := word_bit y b (show 11<13 by decide)
  rcases p with ⟨w,r⟩|⟨w,r⟩
  · rw [w] at u v
    have l : fromEdge y b 11=true := u.symm.trans (by decide)
    have h : fromEdge y b 12=false := v.symm.trans (by decide)
    refine Or.inl ⟨w,?_,r⟩
    by_cases z : d<11
    · rw [a.off _ z (by omega)] at l
      exact False.elim (Bool.false_ne_true l)
    by_cases z : d=12
    · rw [←z,a.on] at h
      exact False.elim (Bool.false_ne_true h.symm)
    omega
  rw [w] at v
  have l : fromEdge y b 12=true := v.symm.trans (by decide)
  refine Or.inr ⟨w,?_,r⟩
  by_cases z : d<12
  · rw [a.off _ z (by omega)] at l
    exact False.elim (Bool.false_ne_true l)
  omega

theorem Twins.possibilities (f : Whole x b c) (p : 13≤i) (h : c+7=b-7+i+d)
    (q : Twins (run x 7) (b-7) i d) :
    (word (run x 7) (b-7) 13=2939 ∧ d=11 ∧ (c-b+1)%3=2) ∨
    (word (run x 7) (b-7) 13=7291 ∧ d=12 ∧ (c-b+1)%6=5) := by
  have g : b-7+13+↑(i-13).toNat=b-7+i := by omega
  have l := q.gap
  have v := q.copy
  obtain ⟨_,_,_,w,_⟩ := q
  have high := w.hi
  have a := Back.accepted f (i-13).toNat (by omega) l (by rwa [g])
  rcases Back.digits w a with ⟨e,k,r⟩|⟨e,k,r⟩
  · exact Or.inl ⟨e,k,by omega⟩
  exact Or.inr ⟨e,k,by omega⟩

theorem Repeated.residue (f : Whole x b c) (age : 17≤t)
    (late : c-b+1<2*(t:Int)) (a : Repeated (run x t) (b-↑t)) : (c-b+1)%3=2 := by
  obtain ⟨i,d,p,h,_,q⟩ := a.twins f age late
  rcases q.possibilities f p h with ⟨_,_,r⟩|⟨_,_,r⟩ <;> omega

/-- For a prescribed initial span, decide if any finite seed can
still split into disjoint copies at the requested age. -/
theorem exactSpan (B : Nat) (age : 17≤t) :
    (∃(x : Row) (b c : Int), Whole x b c ∧ c-b+1=(B:Int) ∧ Repeated (run x t) (b-↑t)) ↔
    2*t≤B ∨ (B%3=2 ∧ 2*t≤B+4) := by
  constructor
  · rintro ⟨x,b,c,f,g,r⟩
    by_cases h : 2*t≤B
    · exact Or.inl h
    have := r.sharp f age
    have := r.residue f age (by omega)
    omega
  rintro (early|⟨rem,late⟩)
  · exact ⟨_,_,_,Equality.solidSpan (B:=B) (by omega),by omega,Equality.solidAt (by omega) early⟩
  exact ⟨_,_,_,Equality.edges (B/3),by omega,Equality.last _ _ (by omega) (by omega)⟩

end Rule30.BlankCode
