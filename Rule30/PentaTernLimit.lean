import Rule30.PentaTernFill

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

def prepared (p : Program Q) (S : List (Label Q)) (s : Two.Config Q)
    (n : Nat) (east : Row) := preset (fill p S (fun k => (play p S s k).2) n) east

variable {n j : Nat} {east : Row}

theorem selected (p : Program Q) (S : List (Label Q)) (s : Two.Config Q)
    (n : Nat) (east : Row) (j : Nat) (l : j<n) :
    Presents (prepared p S s n east) (ticks p S*j) (script p S (play p S s j).2) := by
  rw [←wiring]
  intro i r
  rw [List.length_map] at r
  rw [List.getElem_map,prepared,readCommand,fillAt _ _ _ n j l i r]
  rfl

theorem synced (p : Program Q) (S : List (Label Q)) (s : Two.Config Q)
    (n : Nat) (east : Row) (j : Nat) (l : j≤n) :
    Shared p S (prepared p S s n east) (play p S s) j := by
  have g := actual p S s
  induction j with
  | zero =>
    rw [Shared,Nat.mul_zero,g.row]
    exact ⟨0,Cord.mounted [] [],presetStart _ _⟩
  | succ j ih =>
    obtain ⟨t,a,b⟩ := ih (by omega)
    have d := selected p S s n east j l
    have u := localEnd (presetReturns _ _) b d
    rw [cadence] at u
    refine ⟨eval (script p S (play p S s j).2) t,?_,?_⟩
    · rw [g.advance]
      dsimp only [out,circuit,Drum.runBits]
      exact Cord.runPlain a (script p S (play p S s j).2)
    rw [Nat.mul_succ]
    exact u


theorem prior (p : Program Q) (S : List (Label Q)) (s : Two.Config Q) (n : Nat)
    (east : Row) (j : Nat) (l : j<n) (k : Nat) (r : k<ticks p S) :
    lamp (prepared p S s n east) (ticks p S*j+k)=
      (record (play p S s j).1 (script p S (play p S s j).2) k).1 := by
  obtain ⟨t,a,b⟩ := synced p S s n east j (by omega)
  rw [Cord.agree a]
  exact localStep (presetReturns _ _) b (selected p S s n east j l) k (by rwa [cadence])

theorem finiteHalt (p : Program Q) (S : List (Label Q)) (s : Two.Config Q) (n : Nat)
    (east : Row) (j : Nat) (l : j<n) :
    pulse p S (prepared p S s n east) j=flag p S (play p S s) j :=
  prior p S s n east j l _ (checkBound p S)


end Rule30.Penta.Tern
