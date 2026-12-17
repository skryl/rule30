import Rule30.TrackRibbonResult
import Rule30.TwoFeedbackFiveSplice

/-! Separate the writes and reads in time. At a common early date
all useful letters appear in disjoint intervals of the western tape.
Long zero blocks leave the receiver in its current state. -/
namespace Rule30.TrackAcre
open HiddenTile.Ivy.Fifo (Word)
open TrackRibbon (Group useful)
set_option Elab.async false

/-- Indices in the list of control letters. Each takes five commands. -/
def index : Nat → Nat
  | 0 => 1
  | 1 => 58
  | i+2 => 58+97904*13^i

def start : Nat → Nat
  | 0 => 0
  | i+1 => index i+2

def wait (i : Nat) := index i-start i
def zero (k : Nat) := List.replicate k false
def early : Nat → Word → Word
  | _,[] => []
  | i,a::u => zero (wait i) ++ a::true::early (i+1) u

def rest (g : Group) : Word := [g.1,g.1,g.2.1,g.2.1,g.2.2.2,g.2.2.2]
def tail (gs : List Group) (b : Bool) := gs.flatMap rest ++ [b,b]
def word (gs : List Group) (b : Bool) := early 0 (gs.map useful) ++ tail gs b
def count (m : Nat) := start m+6*m+2
def install (gs : List Group) (b : Bool) := Penta.Parity.board (word gs b)

theorem margin (i : Nat) : start i=0 ∨ 939+711*(5*start i)≤57*(5*index i-1) := by
  match i with
  | 0 => exact Or.inl rfl
  | 1 | 2 => right;decide
  | i+3 =>
    right
    rw [start,index,index,Nat.pow_succ]
    have u : 0<13^i := Nat.pow_pos (by decide)
    omega

theorem pause (i : Nat) : 1≤wait i ∧ start i+wait i=index i := by
  unfold wait
  have h := margin i
  have a : 0<index i := by
    match i with
    | 0 | 1 => decide
    | j+2 => rw [index];omega
  omega

theorem monotone {j k : Nat} (h : j<k) : index j<index k := by
  induction k with
  | zero => contradiction
  | succ k ih =>
    have a := pause (k+1)
    rw [start] at a
    by_cases e : j=k
    · rw [e];omega
    have d := ih (by omega)
    omega

theorem gap (i : Nat) : 1≤index i := by have := pause i;omega

theorem zeros (u v : Nat) : zero (u+v)=zero u ++ zero v := by
  induction u with
  | zero => simp [zero]
  | succ u ih =>
    rw [Nat.succ_add,show zero (u+v+1)=false::zero (u+v) from rfl,ih]
    rfl

theorem width (v : Word) (i : Nat) :
    start i+(early i v).length=start (i+v.length) := by
  induction v generalizing i with
  | nil => simp [early]
  | cons a v ih =>
    have h := ih (i+1)
    rw [early,List.length_append,zero,List.length_replicate,List.length_cons,
      List.length_cons,List.length_cons,show i+(v.length+1)=i+1+v.length by omega]
    rw [start] at h
    have := pause i
    omega

theorem joined (u v : Word) (i : Nat) :
    early i (u++v)=early i u ++ early (i+u.length) v := by
  induction u generalizing i with
  | nil => simp [early]
  | cons d u ih =>
    rw [List.cons_append,early,early,ih,List.length_cons,
      show i+(u.length+1)=i+1+u.length by omega,List.append_assoc]
    rfl

theorem size (gs : List Group) (b : Bool) : (word gs b).length=count gs.length := by
  have e : (tail gs b).length=6*gs.length+2 := by
    induction gs with
    | nil => rfl
    | cons g gs ih =>
      change (rest g ++ tail gs b).length=_
      rw [List.length_append,ih,List.length_cons,show (rest g).length=6 from rfl];omega
  have h := width (gs.map useful) 0
  rw [start,List.length_map,Nat.zero_add,Nat.zero_add] at h
  rw [word,List.length_append,h,e,count];omega

end Rule30.TrackAcre
