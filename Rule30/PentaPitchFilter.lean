import Rule30.PentaPitchSpacing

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

def admitAt (c : Code Q) (j : Nat) := decide (j%c.size%5=0)

theorem boundary (c : Code Q) (s : Two.Config Q) (j h : Nat) :
    admitAt c ((start c s).length+width c.size*j+h)=admitAt c h := by
  rw [admitAt,admitAt,lengthStart,width,Nat.add_assoc,Nat.mul_add_mod,
    Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_add_mod]

theorem vacant (c : Code Q) (l : 10≤c.size) (h : Nat) (e : h=4 ∨ h=9) :
    admitAt c h=false := by
  rw [admitAt,Nat.mod_eq_of_lt (show h<c.size by omega)]
  rcases e with rfl|rfl <;> decide

theorem valid (g : Wired p c d s₀ w f) {j h : Nat} (a : high p c d f j h) :
    admitAt c h=true := by
  obtain ⟨q,r⟩ := armed g j
  obtain ⟨i,u,e,rfl⟩ := (pulse r).mp a
  rw [admitAt,whenAt,Nat.mul_comm _ c.size,Nat.mul_add_mod,Nat.mod_eq_of_lt (c.bound _),
    c.spacing]
  rfl

theorem seeded (c : Code Q) (s : Two.Config Q) {j : Nat} {a : Token Q}
    (e : (start c s)[j]?=some (some a)) : admitAt c j=true := by
  rw [start,hit c.bound] at e
  obtain ⟨i,_,rfl⟩ := e
  rw [admitAt,Nat.mul_add_mod,Nat.mod_eq_of_lt (c.bound _),c.spacing]
  rfl


theorem filtered (g : Wired p c d s₀ w f) (l : 10≤c.size)
    (j h : Nat) (b : h<width c.size) :
    (admitAt c ((start c s₀).length+width c.size*j+h) && found p c d f j h)=
      (f ((start c s₀).length+width c.size*j+h)).2 := by
  apply Bool.eq_iff_iff.mpr
  rw [Bool.and_eq_true,boundary,meaning g,g.delay j h b]
  constructor
  · rintro ⟨e,a|a⟩
    · exact a
    have := vacant c l h a.1
    rw [this] at e
    contradiction
  exact fun a => ⟨valid g a,Or.inl a⟩


end Rule30.Penta.Pitch
