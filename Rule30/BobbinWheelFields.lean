import Rule30.BobbinWheel

/-! A single unconditional bank selects the fourth cell of every
block. Indexing uses only the width at the start of this sweep.
The update theorem allows every selected head to vary independently. -/
namespace Rule30.ForwardLoom.Bobbin.Trit.Wheel
open HiddenTile.Ivy.Fifo (Word line)
open Fifo (phase scan children)
open Weft (Maps Port)
open Alphabet (Mark Page atom enc)
open Tally (Index total marked clean patch)
set_option Elab.async false


def fourths (i : Nat) : Nat → Index
  | 0 => []
  | n+1 => (5*i+3)::fourths (i+1) n

def positions (v : Page) := fourths 0 v.length
def alter : Page → Word → Word
  | d::v,z::a => (atom d).set 3 z++alter v a
  | _,_ => []

variable {u a : Word} {v : Page} {i j n : Nat}

theorem limits (g : j∈fourths i n) : 5*i+3≤j ∧ j<5*(i+n) := by
  induction n generalizing i with
  | zero => contradiction
  | succ n ih =>
    rw [fourths,List.mem_cons] at g
    rcases g with rfl|g
    · omega
    have := ih g
    omega

theorem distinct (i n : Nat) : clean (fourths i n) := by
  induction n generalizing i with
  | zero => trivial
  | succ n ih =>
    refine ⟨⟨i,rfl⟩,?_,ih _⟩
    intro g
    have := limits (i:=i+1) (n:=n) g
    omega

theorem mark (u : Word) (h : u.length=5*i) (v : Page) :
    marked (u++enc v) (fourths i v.length) (digits v) := by
  induction v generalizing i u with
  | nil => trivial
  | cons d v ih =>
    rw [Alphabet.cons]
    change _ ∧ _
    constructor
    · dsimp only
      rw [List.getElem?_append_right (by omega),h,Nat.add_sub_cancel_left,
        List.getElem?_append_left (by rw [Alphabet.length];decide)]
      exact (full _).1
    rw [←List.append_assoc]
    exact ih _ (i:=i+1) (by rw [List.length_append,h,Alphabet.length];omega)

theorem known (v : Page) : marked (enc v) (positions v) (digits v) := mark [] (i:=0) rfl v

theorem modify (u : Word) (h : u.length=5*i) (l : a.length=v.length) :
    patch (u++enc v) (fourths i v.length) a=u++alter v a := by
  induction v generalizing i u a with
  | nil => cases a <;> first | rfl | contradiction
  | cons d v ih =>
    cases a with
    | nil => contradiction
    | cons z a =>
      rw [List.length_cons,fourths,patch,Alphabet.cons,List.set_append_right _ _ (by omega),
        h,Nat.add_sub_cancel_left,List.set_append_left _ _ (by rw [Alphabet.length];decide),
        ←List.append_assoc,alter,←List.append_assoc]
      exact ih _ (i:=i+1) (by
        rw [List.length_append,List.length_set,h,Alphabet.length];omega) (Nat.succ.inj l)

theorem edited (l : a.length=v.length) : Maps (alter v a) (enc (update v a)) := by
  induction v generalizing a with
  | nil => cases a <;> first | exact ⟨rfl,rfl⟩ | contradiction
  | cons d v ih =>
    cases a with
    | nil => contradiction
    | cons z a =>
      rw [update,enc,List.flatMap_append]
      exact Weft.joined (letter d z).1 (ih (Nat.succ.inj l))

theorem change (l : a.length=v.length) :
    Maps (patch (enc v) (positions v) a) (enc (update v a)) := by
  have z : patch (enc v) (positions v) a=alter v a := modify [] (i:=0) rfl l
  rw [z]
  exact edited l

theorem all (v : Page) : (digits v).length=v.length := List.length_map _


end Rule30.ForwardLoom.Bobbin.Trit.Wheel
