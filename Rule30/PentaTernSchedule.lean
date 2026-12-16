import Rule30.PentaTernStream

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

def play (p : Program Q) (S : List (Label Q)) (s : Two.Config Q)
    (n : Nat) : Row × Signals Q :=
  let x := if n=0 then Cord.seed [] [] else
    let a := play p S s (n-1)
    (circuit p S a.1 a.2).field
  let w := if h : n<(start s).length then bit (start s)[n] else
    let i := n-(start s).length
    let a := play p S s (i/3)
    (circuit p S a.1 a.2).slots[i%3]?.getD (fun _ => false)
  (x,w)
termination_by n
decreasing_by
  all_goals first | omega | (have := nonempty s; omega)

theorem entry (p : Program Q) (S : List (Label Q)) (s : Two.Config Q)
    (j : Nat) (l : j<(start s).length) :
    (play p S s j).2=bit (start s)[j] := by
  rw [play,dif_pos l]

theorem carry (p : Program Q) (S : List (Label Q)) (s : Two.Config Q)
    (j : Nat) (i : Nat) (l : i<3) :
    (play p S s ((start s).length+3*j+i)).2=
      (out p S (play p S s) j).slots[i]?.getD (fun _ => false) := by
  let n := (start s).length
  have h : ¬ (n+3*j+i<n) := by omega
  rw [play,dif_neg h]
  have a : (n+3*j+i-n)/3=j := by omega
  have b : (n+3*j+i-n)%3=i := by omega
  dsimp only
  rw [a,b]
  rfl


end Rule30.Penta.Tern
