import Rule30.PentaPitchPeriodic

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

theorem armed (g : Wired p c d s₀ w f) (j : Nat) :
    ∃q, Held (f j).1 (w.stock j) (phase q) := by
  induction j with
  | zero => exact ⟨_,g.row⟩
  | succ j ih =>
    obtain ⟨q,l⟩ := ih
    exact ⟨_,(once g rfl l).1⟩

def echo (p : Program Q) (c : Code Q) (d : Token Q) (j h : Nat) :=
  Triad.alert p (letter c d j) && (decide (h=4) || decide (h=9))

def listen (p : Program Q) (c : Code Q) (d : Token Q) (j h : Nat) :=
  mask p c d j h || echo p c d j h

def found (p : Program Q) (c : Code Q) (d : Token Q) (f : Points) (j h : Nat) :=
  listen p c d j h && tap (f j).1 (f j).2 h

theorem echoTap (g : Wired p c d s₀ w f) (j h : Nat) (l : h=4 ∨ h=9) :
    tap (f j).1 (f j).2 h=tap (f j).1 (f j).2 (column false) := by
  obtain ⟨q,a⟩ := armed g j
  have b := slot c.large (prepare a) (f j).2
  rw [choice c.large (prepare a)]
  exact b.2.2 false h (by have := c.large;omega) (by rcases l with rfl|rfl <;> rfl)


theorem meaning (g : Wired p c d s₀ w f) (j h : Nat) :
    found p c d f j h=true ↔
      high p c d f j h ∨ (h=4 ∨ h=9) ∧ flag p c d f j=true := by
  simp only [found,listen,echo,Bool.and_eq_true,Bool.or_eq_true,permitted,
    decide_eq_true_eq,high,flag]
  constructor
  · rintro ⟨u|⟨a,l⟩,b⟩
    · exact Or.inl ⟨u,b⟩
    exact Or.inr ⟨l,a,(echoTap g j h l).symm.trans b⟩
  rintro (⟨u,b⟩|⟨l,a,b⟩)
  · exact ⟨Or.inl u,b⟩
  exact ⟨Or.inr ⟨a,l⟩,(echoTap g j h l).trans b⟩


end Rule30.Penta.Pitch
