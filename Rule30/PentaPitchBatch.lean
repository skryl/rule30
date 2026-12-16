import Rule30.PentaPitchBlock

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

theorem batch (g : Wired p c d s₀ w f) {j : Nat} {L : Tape Q}
    (e : slide (present c d f) j L.length=L) (r : Held (f j).1 (w.stock j) (phase q)) :
    Held (f (j+L.length)).1 (w.stock (j+L.length))
      (phase (Triad.read p q (strip L)).last) ∧
    slide (present c d f) ((start c s₀).length+width c.size*j) (send p c q L).length=
      send p c q L ∧
    (Heard p c d f j L.length ↔ (Triad.read p q (strip L)).high=true) := by
  induction L generalizing j q with
  | nil =>
    refine ⟨r,rfl,?_⟩
    simp [Heard,strip,Triad.read]
  | cons a L ih =>
    rw [List.length_cons,slide,List.cons.injEq] at e
    obtain ⟨b,t,z⟩ := once g e.1 r
    obtain ⟨v,m,u⟩ := ih e.2 b
    rw [begin,List.length_cons,send]
    dsimp only
    refine ⟨?_,?_,?_⟩
    · rw [show j+(L.length+1)=j+1+L.length by omega]
      exact v
    · rw [List.length_append,join,extent1,t,Nat.add_assoc,←Nat.mul_succ,m]
    rw [heardStep,z,u,Bool.or_eq_true]


end Rule30.Penta.Pitch
