import Rule30.PentaPitchDecode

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

def Heard (p : Program Q) (c : Code Q) (d : Token Q) (f : Points) (j n : Nat) :=
  ∃i,i<n ∧ flag p c d f (j+i)=true

theorem heardStep (p : Program Q) (c : Code Q) (d : Token Q) (f : Points) (j n : Nat) :
    Heard p c d f j (n+1) ↔ flag p c d f j=true ∨ Heard p c d f (j+1) n := by
  constructor
  · rintro ⟨_|i,l,g⟩
    · exact Or.inl g
    right
    exact ⟨i,by omega,by rwa [show j+1+i=j+i.succ by omega]⟩
  rintro (e|⟨i,l,g⟩)
  · exact ⟨0,by omega,e⟩
  exact ⟨i+1,by omega,by rwa [show j+(i+1)=j+1+i by omega]⟩


theorem once (g : Wired p c d s₀ w f) {j : Nat} {a : Option (Token Q)}
    (e : present c d f j=a) (r : Held (f j).1 (w.stock j) (phase q)) :
    Held (f (j+1)).1 (w.stock (j+1)) (phase (shift p q a)) ∧
    slide (present c d f) ((start c s₀).length+width c.size*j) (width c.size)=
      sheet p c q a ∧ flag p c d f j=alarm p q a := by
  subst a
  refine ⟨?_,decode g r,?_⟩
  · have h := (slot c.large (prepare r) (f j).2).2.1
    rw [g.advance]
    unfold shift present
    cases l : (f j).2 <;> rw [l] at h <;> exact h
  rw [flag,choice c.large (prepare r)]
  unfold alarm present
  cases (f j).2 <;> cases q <;> simp


end Rule30.Penta.Pitch
