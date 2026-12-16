import Rule30.PentaMirrorMark

namespace Rule30.Penta.Mirror
set_option Elab.async false
set_option maxRecDepth 4096
variable {D N k t n : Nat}

theorem reflected (g : Good D N) (b : Bits) (t i : Nat) :
    reflect (lane D N b t) (b t) i=true ↔
      ∃k,t=date D N k ∧ i=place D N k ∧ b (send k)=true := by
  rw [reflect,Bool.and_eq_true,marked,shift,picks g]
  constructor
  · rintro ⟨rfl,k,h,v⟩
    have a := (atDue g t k).mp h
    subst t
    rw [meets g] at v
    exact ⟨k,rfl,meets g k,(emits g b k).symm.trans v⟩
  rintro ⟨k,rfl,rfl,h⟩
  exact ⟨(meets g k).symm,k,(coords g k).1,(emits g b k).trans h⟩


theorem inbound (g : Good D N) (b : Bits) (t i : Nat) :
    (lane D N b t).west i=true ↔
      ∃k,date D N k<t ∧ t+i=due D N k ∧ b (send k)=true := by
  induction t generalizing i with
  | zero => simp [lane,initial]
  | succ t ih =>
    rw [lane,tick,Bool.or_eq_true,ih,reflected g]
    constructor
    · rintro (⟨k,h,a,v⟩|⟨k,rfl,r,v⟩)
      · exact ⟨k,by omega,by omega,v⟩
      exact ⟨k,by omega,by have := (coords g k).1;omega,v⟩
    rintro ⟨k,h,a,v⟩
    by_cases l : date D N k<t
    · exact Or.inl ⟨k,l,by omega,v⟩
    exact Or.inr ⟨k,by omega,by have := (coords g k).1;omega,v⟩

theorem returned (g : Good D N) (b : Bits) (t : Nat) :
    (lane D N b t).west 0=true ↔ ∃k,t=due D N k ∧ b (send k)=true := by
  rw [inbound g]
  constructor
  · rintro ⟨k,_,e,v⟩
    exact ⟨k,e,v⟩
  rintro ⟨k,rfl,v⟩
  exact ⟨k,by have := coords g k;omega,rfl,v⟩


end Rule30.Penta.Mirror
