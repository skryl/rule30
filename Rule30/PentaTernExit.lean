import Rule30.PentaTernIsolation
import Rule30.PentaDelayLink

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

theorem delayLeads {y : Row} {w : Bits} (g : Five.Live x w y s) (m : Nat)
    (l : m<3*w.length) : Screen x m := by
  let k := m/3
  have t : k<w.length := by omega
  have h : Five.Live x (w.take k ++ w.drop k) y s := by rwa [List.take_append_drop]
  have e := Five.Live.execute h
  rw [List.length_take,Nat.min_eq_left (Nat.le_of_lt t),←sameFrame] at e
  have n : (w.drop k).length>0 := by rw [List.length_drop];omega
  cases z : w.drop k with
  | nil => rw [z] at n;contradiction
  | cons b v =>
    rw [z] at e
    obtain ⟨a,c,d⟩ := tripleScreen e
    rcases (show m=3*k ∨ m=3*k+1 ∨ m=3*k+2 by omega) with u|u|u
    · exact Eq.mpr (congrArg (Screen x) u) a
    · exact Eq.mpr (congrArg (Screen x) u) c
    exact Eq.mpr (congrArg (Screen x) u) d


theorem opening {a n : Nat} (r : 5≤a) (l : a+6≤n) (east : Row) (b : Bool) :
    ∃m,3*(n-1)≤m ∧ m<3*n ∧ ¬Screen (Delay.install a n east b) m := by
  let x := Delay.install a n east b
  have d := Delay.transfer a n r l east b
  have g : Revision x a (Delay.altered x a (!b)) := by
    intro i u
    rw [Delay.altered,if_neg (by omega)]
  have t : pin x n=b := d.2.2.1.1
  have u := (d.2.2.2 (!b)).1
  rw [show 39*(n-a)-8=39*n-(39*a+8) by omega] at u
  have z : run (Delay.altered x a (!b)) (39*n-(39*a+8)) (-1-18*↑n)≠pin x n := by
    rw [t,u]
    cases b <;> decide
  obtain ⟨m,_,v,w⟩ := necessary (by omega : a<n) g z
  refine ⟨m,?_,v,w⟩
  exact Nat.le_of_not_gt fun h => w (delayLeads
    (Delay.mounted (Delay.script (a-5) (n-a-6)) east b) m (by rw [Delay.length];omega))


end Rule30.Penta.Tern
