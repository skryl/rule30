import Rule30.PentaTernInfinite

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

open Control Routing.Op

/-- State-independent protection of the command field at turn m.
No packet or Tern assumptions. -/
def Screen (x : Row) (m : Nat) : Prop :=
  ∃q,(Dense.cmd q).Safe ∧ (Dense.cmd q).Present (Recurrent.frame x m)

def Shielded (x : Row) := ∀m,Screen x m

theorem firstScreen {z : Row} {m q : Nat} (h : (Dense.cmd q).Safe)
    (g : LeftEq (Recurrent.frame x m) ((Dense.cmd q).load z)) :
    Screen x m ∧ LeftEq (Recurrent.frame x (m+1)) z := by
  obtain ⟨a,d⟩ := readied h g
  refine ⟨⟨q,h,a⟩,?_⟩
  intro i l
  have e := d i l
  change run (Recurrent.frame x m) 13 (i+13-19)=z i at e
  rw [Recurrent.frame_step]
  change run (Recurrent.frame x m) 13 (i-6)=z i
  rwa [show i-6=i+13-19 by omega]

theorem tripleScreen {v : Bits} {y : Row} {k : Nat}
    (h : Five.Live (frame x k) (b::v) y s) :
    Screen x (3*k) ∧ Screen x (3*k+1) ∧ Screen x (3*k+2) := by
  have g := h.base
  rw [sameFrame] at g
  have a (c : Bool) : (Dense.cmd (Five.code c)).Safe :=
    Dense.shielded (by decide +revert +kernel)
  have u := firstScreen (a b) (z:=Dense.load [Five.code false,Five.code false] (Five.load v y)) g
  have t := firstScreen (a false) (z:=Dense.load [Five.code false] (Five.load v y)) u.2
  exact ⟨u.1,t.1,(firstScreen (a false) (z:=Five.load v y) t.2).1⟩


theorem presetShielded (w : Bits) (east : Row) : Shielded (preset w east) := by
  intro m
  let k := m/3
  obtain ⟨s,r⟩ := progression w east k
  have u : ∃b v,Five.Live (frame (preset w east) k) (b::v) Five.Dwell.profile s := by
    cases e : w.drop k with
    | nil =>
      rw [e] at r
      exact ⟨_,_,Cord.zero r⟩
    | cons b v =>
      rw [e] at r
      exact ⟨_,_,r⟩
  obtain ⟨_,_,h⟩ := u
  obtain ⟨p,q,t⟩ := tripleScreen h
  rcases (show m=3*k ∨ m=3*k+1 ∨ m=3*k+2 by omega) with l|l|l
  · exact Eq.mpr (congrArg (Screen (preset w east)) l) p
  · exact Eq.mpr (congrArg (Screen (preset w east)) l) q
  exact Eq.mpr (congrArg (Screen (preset w east)) l) t

theorem westShielded (p : Program Q) (S : List (Label Q)) (s : Two.Config Q)
    (east : Row) : Shielded (west p S s east) := by
  intro m
  have g : Shielded (prepared p S s (m+1) east) := presetShielded _ _
  obtain ⟨q,a,h⟩ := g m
  refine ⟨q,a,?_⟩
  intro i l
  refine (h i l).trans ?_
  symm
  change run _ (13*m) (-19+↑i-6*↑m)=run _ (13*m) (-19+↑i-6*↑m)
  apply light_cone
  intro j d _
  have := wide p S (m+1)
  apply agrees
  omega


end Rule30.Penta.Tern
