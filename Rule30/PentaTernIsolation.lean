import Rule30.PentaTernBreak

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

/-- Any causal change from a Tern lamp to a future Tern pin requires a
turn outside the class of 13-tick command screens between them. -/
theorem insulated {k j : Nat} {z : Row} (l : k<j) (e : Revision x k z)
    (g : ∀m,3*k<m → m<3*j → Screen x m) :
    run z (39*j-(39*k+8)) (-1-18*↑j)=pin x j := by
  have h := behind (3*j-(3*k+1)) e (fun m a b => g m a (by omega))
  rw [show 3*k+1+(3*j-(3*k+1))=3*j by omega] at h
  rw [pin,sameFrame]
  have v := h (-1) (by decide)
  rw [later,show 3*k+1+(3*j-(3*k+1))=3*j by omega,
    show 5+13*(3*j-(3*k+1))=39*j-(39*k+8) by omega,
    show 6*↑(3*j:Nat)=18*(j:Int) by omega] at v
  exact v.symm

theorem necessary {k j : Nat} {z : Row} (l : k<j) (e : Revision x k z)
    (diff : run z (39*j-(39*k+8)) (-1-18*↑j)≠pin x j) :
    ∃m,3*k<m ∧ m<3*j ∧ ¬Screen x m := by
  apply Classical.byContradiction
  intro a
  apply diff
  apply insulated l e
  intro m u v
  exact Classical.byContradiction fun h => a ⟨m,u,v,h⟩


def invert (x : Row) (k : Nat) := Recurrent.toggle (run x (39*k+8)) (-1-18*↑k)

theorem changed (x : Row) (k : Nat) : invert x k (-1-18*↑k)=(!lamp x k) := by
  rw [invert,Recurrent.toggle,if_pos rfl,lamp]

theorem diagnostic {k j : Nat} (g : Shielded x) (l : k<j) :
    run (invert x k) (39*j-(39*k+8)) (-1-18*↑j)=pin x j := by
  refine insulated l ?_ (fun m _ _ => g m)
  intro i u
  rw [invert,Recurrent.toggle,if_neg (by omega)]

theorem inert (p : Program Q) (S : List (Label Q)) (s : Two.Config Q)
    (east : Row) (k j : Nat) (l : k<j) :
    let x := west p S s east
    run (invert x k) (39*j-(39*k+8)) (-1-18*↑j)=pin x j :=
  diagnostic (westShielded p S s east) l

theorem boundedInert (w : Bits) (east : Row) (k j : Nat) (l : k<j) :
    run (invert (preset w east) k) (39*j-(39*k+8)) (-1-18*↑j)=pin (preset w east) j :=
  diagnostic (presetShielded w east) l


end Rule30.Penta.Tern
