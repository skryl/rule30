import Rule30.PentaTernPorts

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

/-- These quantities are sampled on one unmodified orbit. No writing. -/
def frame (x : Row) (k : Nat) : Row := fun i => run x (39*k) (i-18*(k:Int))
def pin (x : Row) (k : Nat) := frame x k (-1)
def lamp (x : Row) (k : Nat) := run x (39*k+8) (-1-18*(k:Int))
def holds (x : Row) (k : Nat) (s : Digit) := Packet.Has (frame x k) 0 8 (Five.packet s)

/-- A local interface at one block. It imposes no specific control
field west of the pin. Only the actual input, output and packet matter. -/
def Returns (x : Row) := ∀k s,holds x k s →
  lamp x k=beam (pin x k) s ∧ holds x (k+1) (Five.act (pin x k) s)

def Presents (x : Row) (k : Nat) (w : Bits) :=
  ∀i (l : i<w.length),pin x (k+i)=w[i]

theorem localStep {k : Nat} {w : Bits} (h : Returns x) (r : holds x k s)
    (d : Presents x k w) (i : Nat) (l : i<w.length) :
    lamp x (k+i)=(symbol w s i).1 := by
  induction w generalizing k s i with
  | nil => contradiction
  | cons b w ih =>
    have e : pin x k=b := d 0 (by simp)
    obtain ⟨z,t⟩ := h _ _ r
    rw [e] at z t
    cases i with
    | zero => exact z
    | succ i =>
      have a : Presents x (k+1) w := by
        intro j hj
        rw [show k+1+j=k+(j+1) by omega,d _ (by simpa using hj),List.getElem_cons_succ]
      rw [show k+i.succ=k+1+i by omega]
      exact ih t a i (by simpa using l)


theorem localEnd {k : Nat} {w : Bits} (h : Returns x) (r : holds x k s)
    (d : Presents x k w) : holds x (k+w.length) (eval w s) := by
  induction w generalizing k s with
  | nil => exact r
  | cons b w ih =>
    have e : pin x k=b := d 0 (by simp)
    have t := (h _ _ r).2
    rw [e] at t
    rw [List.length_cons,show k+(w.length+1)=k+1+w.length by omega,eval]
    apply ih t
    intro i l
    rw [show k+1+i=k+(i+1) by omega,d _ (by simpa using l),List.getElem_cons_succ]


end Rule30.Penta.Tern
