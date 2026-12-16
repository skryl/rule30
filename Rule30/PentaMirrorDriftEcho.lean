import Rule30.PentaMirrorDriftLane

/-! Exact return for any raw input, including arbitrary values
between the taps and an independent preload. -/
namespace Rule30.Penta.Mirror.Drift
set_option Elab.async false
set_option maxRecDepth 4096


variable {D N : Nat} (g : Good D N) (e : Bool) (a b : Bits)
include g

theorem inbound (t i : Nat) :
    (line D N e a b t).west i=true ↔ a (t+i)=true ∨
      e=true ∧ ∃k,date D N k<t ∧ t+i=due D N k ∧ b (send k)=true := by
  induction t generalizing i with
  | zero => simp [line,freshLine]
  | succ t ih =>
    rw [line,update]
    dsimp only
    rw [Bool.or_eq_true,ih,reflected g,show t+(i+1)=t.succ+i by omega]
    constructor
    · rintro ((h|⟨u,k,l,y,v⟩)|⟨u,k,rfl,b',v⟩)
      · exact Or.inl h
      · exact Or.inr ⟨u,k,by omega,y,v⟩
      exact Or.inr ⟨u,k,by omega,by have := (coords g k).1;omega,v⟩
    rintro (h|⟨u,k,l,y,v⟩)
    · exact Or.inl (Or.inl h)
    by_cases d : date D N k<t
    · exact Or.inl (Or.inr ⟨u,k,d,y,v⟩)
    exact Or.inr ⟨u,k,by omega,by have := (coords g k).1;omega,v⟩

theorem exact (t : Nat) :
    (line D N e a b t).west 0=true ↔ a t=true ∨
      e=true ∧ ∃k,t=due D N k ∧ b (send k)=true := by
  rw [inbound g,Nat.add_zero]
  constructor
  · rintro (h|⟨u,k,_,y,v⟩)
    · exact Or.inl h
    exact Or.inr ⟨u,k,y,v⟩
  rintro (h|⟨u,k,rfl,v⟩)
  · exact Or.inl h
  exact Or.inr ⟨u,k,by have := coords g k;omega,rfl,v⟩

theorem causal (t : Nat) :
    (line D N true a b t).west 0≠(line D N false a b t).west 0 ↔
      a t=false ∧ ∃k,t=due D N k ∧ b (send k)=true := by
  rw [Ne,Bool.eq_iff_iff,exact g,exact g]
  cases v : a t <;> simp

end Rule30.Penta.Mirror.Drift
