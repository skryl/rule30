import Rule30.PentaPitchListen

namespace Rule30.Penta.Pitch
open Rule30.Two.Feedback
open Five (Device Live Held eval act compose)
open Tern (phase Bits)
set_option Elab.async false
set_option maxRecDepth 4096
variable {x y z : Row} {q b r t : Bool} {s : Digit} {i k R : Nat}
open Triad (Token)
open Counter (Program)
variable {Q : Type} {p : Program Q}
variable {α : Type} {u : Option α} {a : α} {L : List (Option α)}
variable {c : Code Q} {d : Token Q} {s₀ : Two.Config Q} {w : Supply p c d} {f : Points}

theorem ends (g : Wired p c d s₀ w f) {j h : Nat} (a : high p c d f j h) :
    2*c.size≤h ∧ h<15*c.size := by
  obtain ⟨q,r⟩ := armed g j
  obtain ⟨b,i,v,e,rfl⟩ := (sends c (prepare r) _ _ _).mp a
  have u := Triad.limit p q (letter c d j)
  have l : i<3 := by
    apply Nat.lt_of_not_ge
    intro z
    rw [List.getElem?_eq_none (by omega)] at e
    contradiction
  refine ⟨?_,bounded c q l v⟩
  have t : 2≤column q := by cases q <;> decide
  exact Nat.le_trans (Nat.mul_le_mul_right c.size (show 2≤5*i+column q by omega))
    (Nat.le_add_right _ _)

theorem separated (c : Code Q) (q : Bool) {i k : Nat} (l : i<k) (a b : Token Q) :
    whenAt c q i a+4*c.size<whenAt c q k b := by
  have d := Nat.mul_le_mul_right c.size (show 5*i+column q+5≤5*k+column q by omega)
  rw [Nat.add_mul] at d
  have := c.bound a
  rw [whenAt,whenAt]
  omega


theorem noPair (g : Wired p c d s₀ w f) {j h : Nat} (a : high p c d f j h) :
    ¬ high p c d f j (h+5) := by
  intro b
  obtain ⟨q,r⟩ := armed g j
  obtain ⟨i,u,e,x⟩ := (pulse r).mp a
  obtain ⟨k,v,m,y⟩ := (pulse r).mp b
  have := c.large
  rcases Nat.lt_trichotomy i k with l|l|l
  · have := separated c q l u v
    omega
  · subst k
    have f := Option.some.inj (e.symm.trans m)
    subst v
    omega
  have := separated c q l v u
  omega

theorem pair (g : Wired p c d s₀ w f) (l : 10≤c.size) (j h : Nat) :
    found p c d f j h=true ∧ found p c d f j (h+5)=true ↔
      h=4 ∧ flag p c d f j=true := by
  rw [meaning g,meaning g]
  constructor
  · rintro ⟨a|⟨r,b⟩,a'|⟨r',b'⟩⟩
    · exact (noPair g a a').elim
    · have := ends g a
      omega
    · have := ends g a'
      omega
    exact ⟨by omega,b⟩
  rintro ⟨rfl,b⟩
  exact ⟨Or.inr ⟨Or.inl rfl,b⟩,Or.inr ⟨Or.inr rfl,b⟩⟩


end Rule30.Penta.Pitch
