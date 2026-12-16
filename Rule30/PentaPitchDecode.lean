import Rule30.PentaPitchPorts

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

theorem target (c : Code Q) (d : Token Q) (s : Two.Config Q)
    (j : Nat) (q : Bool) (i : Nat) (a : Token Q) :
    letter c d ((start c s).length+width c.size*j+whenAt c q i a)=a := by
  rw [letter,lengthStart,Nat.add_assoc,Nat.add_comm (c.size*_),←issued,identify]
  rfl

theorem pulse {j h : Nat} (r : Held (f j).1 (w.stock j) (phase q)) :
    high p c d f j h ↔
      ∃i a,(emit p q (present c d f j))[i]?=some a ∧ h=whenAt c q i a := by
  rw [high,sends c (prepare r),present]
  split
  · rename_i e
    simp [emit,e,scheduled]
  rename_i e
  simp [e,emit]


theorem decode (g : Wired p c d s₀ w f) {j : Nat}
    (r : Held (f j).1 (w.stock j) (phase q)) :
    slide (present c d f) ((start c s₀).length+width c.size*j) (width c.size)=
      sheet p c q (present c d f j) := by
  suffices z : ∀h,h<(sheet p c q (present c d f j)).length → ∀a,
      present c d f ((start c s₀).length+width c.size*j+h)=some a ↔
      (sheet p c q (present c d f j))[h]?=some (some a) by
    have e := extSlide z
    rwa [extent1] at e
  intro h l a
  rw [extent1] at l
  have z := (g.delay j h l).trans (pulse r)
  rw [sheetAt,present]
  constructor
  · intro e
    split at e
    · rename_i ok
      obtain ⟨i,a',u,rfl⟩ := z.mp ok
      rw [target] at e
      rw [←Option.some.inj e]
      exact ⟨i,u,rfl⟩
    contradiction
  rintro ⟨i,u,rfl⟩
  rw [if_pos (z.mpr ⟨i,a,u,rfl⟩),target]


end Rule30.Penta.Pitch
