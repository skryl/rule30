import Rule30.PentaTernSync

namespace Rule30.Penta.Tern
open Rule30.Two.Feedback
open Rule30.Two.Feedback.Five (eval compose)
open Cord (Ready symbol record beam)
open Triad (Token)
open Counter (Program)
set_option Elab.async false
set_option maxRecDepth 4096
variable {α Q : Type} {s : Digit} {q b c : Bool} {x : Row}
variable [DecidableEq Q] {p : Program Q}
variable {S : List (Label Q)} {a : Slot Q} {L : Tape Q}
variable {s₀ : Two.Config Q} {f : Points Q}

theorem matched (h : Covers S) (m : Mount p S s₀ x) (j : Nat) :
    Match p S s₀ x (play p S s₀) j := by
  have g := actual p S s₀
  induction j using Nat.strongRecOn with
  | ind j ih =>
    constructor
    · cases j with
      | zero =>
        rw [Shared,Nat.mul_zero,g.row]
        exact ⟨0,Cord.mounted [] [],m.beginAt⟩
      | succ j => exact nextPhase m g (ih j (by omega))
    by_cases l : j<(start s₀).length
    · rw [feed,dif_pos l,entry _ _ _ j l]
    let n := (start s₀).length
    let k := (j-n)/3
    let i := (j-n)%3
    have e : j=n+3*k+i := by omega
    have a : k<j := by
      have := nonempty s₀
      omega
    rw [e]
    exact relay h m (ih k a) i (by omega)

theorem measuredHalt (h : Covers S) (m : Mount p S s₀ x) (j : Nat) :
    pulse p S x j=flag p S (play p S s₀) j :=
  sameLamp m (matched h m j) _ (checkBound p S)


end Rule30.Penta.Tern
