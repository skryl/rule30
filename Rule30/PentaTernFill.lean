import Rule30.PentaTernPreset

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

def fill (p : Program Q) (S : List (Label Q)) (v : Nat → Signals Q) : Nat → Bits
  | 0 => []
  | n+1 => fill p S v n ++ script p S (v n)

theorem fillLength (p : Program Q) (S : List (Label Q)) (v : Nat → Signals Q)
    (n : Nat) : (fill p S v n).length=ticks p S*n := by
  induction n with
  | zero => simp [fill]
  | succ n ih =>
    rw [fill,List.length_append,ih,cadence,Nat.mul_succ]

theorem fillAt (p : Program Q) (S : List (Label Q)) (v : Nat → Signals Q)
    (n j : Nat) (l : j<n) (i : Nat) (r : i<(pins p S).length) :
    (fill p S v n)[ticks p S*j+i]?=some (sample (v j) (pins p S)[i]) := by
  induction n with
  | zero => contradiction
  | succ n ih =>
    rw [fill]
    by_cases h : j=n
    · subst j
      rw [List.getElem?_append_right (by rw [fillLength];omega),fillLength,
        Nat.add_sub_cancel_left,←wiring,List.getElem?_map,List.getElem?_eq_getElem r]
      rfl
    have e : ticks p S*j+i<(fill p S v n).length := by
      rw [fillLength]
      rw [size] at r
      have u := Nat.mul_le_mul_left (ticks p S) (show j+1≤n by omega)
      rw [Nat.mul_succ] at u
      omega
    rw [List.getElem?_append_left e,ih (by omega)]


end Rule30.Penta.Tern
