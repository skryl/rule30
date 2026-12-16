import Rule30.CopperGuardTrack

/-!
A single width determines all command indices through the first
substitution. Letter values affect neither the number of thinning
rounds nor any of the selected raw command ranks.
-/
namespace Rule30.Copper.GuardTrack
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open Weave (Machine start input letter cost stream middle slot)
open Track (machine)
open Queue.Flare.Focus.Path (live)
set_option maxRecDepth 8192

def offset (h : Nat) : Nat → Nat
  | 0 => 0
  | i+1 => offset h i + 20*size (h-i)
def rank (h i : Nat) := offset h i + 8
def last (h : Nat) := rank h (h+1)
def schedule (P w : Word) := Weave.clock (table P) (false,w)

variable (P w : Word) {h : Nat}

theorem down (l : w.length=size h) (i : Nat) (u : i≤h) :
    ∃ v, (machine P).state (false,w) i=(false,v) ∧
      v.length=size (h-i) ∧ ∀j : Nat, v[j]?=w[2^i*j]? := by
  apply Track.down
  rw [l,size,size,←Nat.mul_assoc,←Nat.pow_add,Nat.add_sub_of_le u]

theorem three (l : w.length=size h) :
    ∃ a b, (machine P).state (false,w) (h+1)=(true,[a,chosen w h,b]) := by
  obtain ⟨v,g,e,r⟩ := Track.half_selection P w h 1 l
  have y := r 1
  change v[1]?=w[2^h*2]? at y
  rw [get _ l] at y
  match v with
  | a::x::b::v =>
    have q : v=[] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at e;omega)
    rw [show x=chosen w h from Option.some.inj y,q] at g
    exact ⟨_,_,g⟩
  | [] | [_] | [_,_] => simp at e

theorem synchronized (l : w.length=size h) (i : Nat) (u : i≤h+1) :
    schedule P w i=offset h i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    obtain ⟨v,d,e,_⟩ := down P w l i (by omega)
    have y := ih (by omega)
    rw [schedule] at y ⊢
    rw [Weave.clock,y,show table P=(machine P).compile from rfl,
      Machine.simulated,d,←show table P=(machine P).compile from rfl,thinning,e,offset]

theorem runTo (i : Nat) :
    atCommand P w (schedule P w i)=start (table P) ((machine P).state (false,w) i) := by
  rw [atCommand,Queue.Flare.Focus.Path.state,initial]
  exact Machine.reached _ _ _

theorem boundary (l : w.length=size h) (i : Nat) (u : i≤h+1) :
    atCommand P w (offset h i)=start (table P) ((machine P).state (false,w) i) := by
  rw [←synchronized P w l i u,runTo]

theorem grows (h i : Nat) : offset h i<offset h (i+1) := by
  rw [offset]
  exact Nat.lt_add_of_pos_right (Nat.mul_pos (by decide)
    (Nat.mul_pos (Nat.two_pow_pos _) (by decide)))

theorem ordered (h : Nat) {i j : Nat} (u : i<j) : rank h i<rank h j := by
  induction j with
  | zero => omega
  | succ j ih =>
    have q : rank h j<rank h (j+1) := Nat.add_lt_add_right (grows h j) 8
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ u) with rfl|a
    · exact q
    exact Nat.lt_trans (ih a) q

end Rule30.Copper.GuardTrack
