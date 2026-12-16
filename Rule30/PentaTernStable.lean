import Rule30.PentaTernWindow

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

open Routing.Op
open Control

theorem closed (u : Bits) (x y : Row) :
    Pins (Five.load u x) (57*u.length) (Five.load u y) := by
  induction u with
  | nil =>
    intro i l r
    simp at l
    omega
  | cons b v ih =>
    have e := Dense.pins (Five.safe b) ih
    rw [List.length_cons,Nat.mul_succ,Nat.add_comm]
    exact e

theorem folded (u v : Bits) (x : Row) : Five.load (u++v) x=Five.load u (Five.load v x) := by
  induction u with
  | nil => rfl
  | cons b w ih =>
    rw [List.cons_append,Five.load,Five.load,ih]

theorem fillPrefix (p : Program Q) (S : List (Label Q)) (v : Nat → Signals Q)
    (n m : Nat) (l : n≤m) : ∃w,fill p S v m=fill p S v n ++ w := by
  induction m with
  | zero => exact ⟨[],by rw [show n=0 by omega,List.append_nil]⟩
  | succ m ih =>
    by_cases e : n=m+1
    · exact ⟨[],by rw [e,List.append_nil]⟩
    obtain ⟨w,h⟩ := ih (by omega)
    exact ⟨w++script p S (v m),by rw [fill,h,List.append_assoc]⟩


theorem stable (p : Program Q) (S : List (Label Q)) (s : Two.Config Q)
    (east : Row) (n m : Nat) (l : n≤m) (i : Int) (a : -57*↑(ticks p S*n)≤i) :
    prepared p S s n east i=prepared p S s m east i := by
  by_cases b : i<0
  · let v := fun k => (play p S s k).2
    obtain ⟨w,u⟩ := fillPrefix p S v n m l
    have r := closed (fill p S v n) Five.Dwell.profile (Five.load w Five.Dwell.profile)
    rw [fillLength] at r
    change preset (fill p S v n) east i=preset (fill p S v m) east i
    rw [u,preset,if_pos b,preset,if_pos b,folded]
    exact r i (by omega) b
  simp only [prepared,preset,if_neg b]


end Rule30.Penta.Tern
