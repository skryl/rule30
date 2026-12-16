import Rule30.PentaTernRun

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

theorem progression (w : Bits) (east : Row) (k : Nat) :
    ∃s,Five.Live (frame (preset w east) k) (w.drop k) Five.Dwell.profile s := by
  induction k with
  | zero =>
    rw [sameFrame,Nat.mul_zero,Recurrent.frame_zero,List.drop_zero]
    exact ⟨_,loaded _ _⟩
  | succ k ih =>
    obtain ⟨s,h⟩ := ih
    rw [stepFrame,←List.drop_drop]
    cases e : w.drop k with
    | nil =>
      rw [e] at h
      exact ⟨_,(Cord.zero h).next⟩
    | cons b v =>
      rw [e] at h
      exact ⟨_,h.next⟩

theorem readCommand (w : Bits) (east : Row) (k : Nat) :
    pin (preset w east) k=w[k]?.getD false := by
  obtain ⟨s,h⟩ := progression w east k
  have f : w[k]?=(w.drop k)[0]? := by rw [List.getElem?_drop,Nat.add_zero]
  rw [f]
  cases e : w.drop k with
  | nil =>
    rw [e] at h
    exact (Cord.zero h).command
  | cons b v =>
    rw [e] at h
    exact h.command


theorem presetStart (w : Bits) (east : Row) : holds (preset w east) 0 0 := by
  rw [holds,sameFrame,Nat.mul_zero,Recurrent.frame_zero]
  exact (loaded w east).data

theorem presetReturns (w : Bits) (east : Row) : Returns (preset w east) := by
  intro k s e
  obtain ⟨t,h⟩ := progression w east k
  have p : holds (preset w east) k t := h.data
  have u : ∃b v,Five.Live (frame (preset w east) k) (b::v) Five.Dwell.profile t := by
    cases a : w.drop k with
    | nil =>
      rw [a] at h
      exact ⟨_,_,Cord.zero h⟩
    | cons b v =>
      rw [a] at h
      exact ⟨_,_,h⟩
  obtain ⟨b,v,g⟩ := u
  rw [distinct e p,pin,g.command,sameMark,holds,stepFrame]
  exact ⟨Print.flash g,g.next.data⟩


end Rule30.Penta.Tern
