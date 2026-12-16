import Rule30.PentaPitchPlay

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

theorem carry (p : Program Q) (c : Code Q) (d : Token Q) (s : Two.Config Q)
    (j h : Nat) (l : h<width c.size) :
    (play p c d s ((start c s).length+width c.size*j+h)).2=true ↔
      high p c d (play p c d s) j h := by
  let n := (start c s).length
  have a : ¬ n+width c.size*j+h<n := by omega
  rw [play,if_neg a]
  dsimp only
  rw [Nat.add_assoc,Nat.add_sub_cancel_left,Nat.mul_add_mod,Nat.mod_eq_of_lt l,
    Nat.mul_add_div (Nat.zero_lt_of_lt l),Nat.div_eq_of_lt l,Nat.add_zero,copy,
    Bool.and_eq_true,permitted]
  rfl

theorem actual (p : Program Q) (c : Code Q) (d : Token Q) (s : Two.Config Q) :
    Wired p c d s (supply p c d) (play p c d s) := by
  constructor
  · rw [play,if_pos rfl]
    exact loaded p c d
  · exact entry p c d s
  · intro j
    rw [play,if_neg (Nat.succ_ne_zero j)]
    rfl
  exact carry p c d s


end Rule30.Penta.Pitch
