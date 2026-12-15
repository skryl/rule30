import Rule30.CompassBellCrestTempoFieldCarryAltoDecision

/-! A cyclic tag program generates three pairs per letter. Every generated command appends two new ones, even when the final pair is negative. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Clave
open Pulse (Word)
open Rule30.HiddenTile


def writer (b : Bool) : Word := [false,false,false,false,false,false,!b,b]
def command (b : Bool) : Word := [false,true,true,false,b,b,false,false]
def rule (i : Nat) : Word :=
  if i=2 then command false++command false else if i=6 then command false else
  if i=7 then command true else []

def program : CTS.Program where
  size := 8
  positive := by decide
  rules i := rule i.val

abbrev Entry := CTS.Config program
def cfg (n : Nat) (w : Word) : Entry := ⟨⟨n%8,Nat.mod_lt _ (by decide)⟩,w⟩
def go (x : Entry) (i : Nat) := iterateSource CTS.next x i
def marked (x : Entry) := x.phase.val=5 ∧ x.tape.head?=some true
def begin (w : Word) := CTS.initial program ((false::w).flatMap writer)
def makes (w : Word) := 8*(false::w).length
def turn (w : Word) (j : Nat) := makes w+8*j
def symbol (w : Word) (j : Nat) := ((false::w)[j]?).getD false

theorem plus (x : Entry) (i j : Nat) : go x (i+j)=go (go x i) j := Focus.Path.plus _ _ _

theorem pop (p : Nat) (b : Bool) (w : Word) :
    CTS.next (cfg p (b::w))=cfg (p+1) (w++if b then rule (p%8) else []) := by
  cases b <;> simp [cfg,CTS.next,program] <;> omega

theorem head (p : Nat) (u v : Word) (i : Nat) (l : i<u.length) :
    let y := go (cfg p (u++v)) i
    y.phase.val=(p+i)%8 ∧ y.tape.head?=u[i]? := by
  induction i generalizing p u v with
  | zero => cases u <;> simp [go,iterateSource,cfg] at *
  | succ i ih =>
    cases u with
    | nil => simp at l
    | cons b u =>
      rw [List.length_cons] at l
      simp only [List.cons_append,go,iterateSource,pop,List.append_assoc,List.getElem?_cons_succ]
      rw [←go,show p+(i+1)=p+1+i by omega]
      exact ih _ _ _ (by omega)

theorem write (b : Bool) (v : Word) :
    go (cfg 0 (writer b++v)) 8=cfg 0 (v++command b) := by
  cases b <;> simp [go,iterateSource,pop,writer,command,rule]
  all_goals rfl

theorem append (b : Bool) (v : Word) :
    go (cfg 0 (command b++v)) 8=cfg 0 (v++(command false++command false)) := by
  cases b <;> simp [go,iterateSource,pop,command,rule]
  all_goals rfl

theorem safe (b : Bool) (v : Word) (i : Nat) (l : i<8) :
    ¬marked (go (cfg 0 (writer b++v)) i) := by
  obtain ⟨a,c⟩ := head 0 (writer b) v i l
  rw [marked,a,c,Nat.zero_add,Nat.mod_eq_of_lt l]
  rintro ⟨rfl,e⟩
  simp [writer] at e

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Clave
