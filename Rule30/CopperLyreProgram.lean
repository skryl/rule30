import Rule30.CopperLyreStop

/-! A fixed binary cyclic tag program. Data letters write one new record each. A flag writes two flags. -/
namespace Rule30.Copper.Lyre
open Rotor.Front.Pair.Compass
open Queue.Flare
open Queue.Flare.Drift
open Queue.Flare.Drift.Meet
open Rule30.Quick.Stop.Free.Port.Cadence
open Mill (trace First double splice slide slideRun slideWord)
open Mill.Socket (bare clock Quiet Hit)
open Center.Reverse (word)
set_option Elab.async false

open CTS (Program Config initial next)
open Queue.Flare.Focus.Path (plus)

def low : Word := [false,false,true,true,true,true,true,false]
def high : Word := [false,true,false,false,false,false,false,false]
def flag : Word := [false,true,true,false,true,false,false,true]

def table : Program where
  size := 8
  positive := by decide
  rules j := if j.val=1 ∨ j.val=7 then flag else if j.val=3 then low else []

def letter (b : Bool) : Word := if b then high else low
def child (b : Bool) : Word := if b then flag else low
def input (w : Word) := w.flatMap letter
def children (w : Word) := w.flatMap child
def pops (w : Word) (n : Nat) := iterateSource next (initial table w) (8*n)
def source (w : Word) (n : Nat) := pops (input w) n

theorem split (w v : Word) (j k : Nat) (h : pops w j=initial table v) :
    pops w (j+k)=pops v k := by
  unfold pops at *
  rw [Nat.mul_add,plus,h]

theorem lowStep (w : Word) : pops (low++w) 1=initial table (w++low) := by
  simp [pops,low,iterateSource,CTS.initial,CTS.next,table]
  simp [show ((3 : Fin 8).val)=3 from rfl] <;> decide +kernel

theorem highStep (w : Word) : pops (high++w) 1=initial table (w++flag) := by
  simp [pops,high,iterateSource,CTS.initial,CTS.next,table]
  simp [show ((3 : Fin 8).val)=3 from rfl] <;> decide +kernel

theorem flagStep (w : Word) : pops (flag++w) 1=initial table (w++(flag++flag)) := by
  simp [pops,flag,iterateSource,CTS.initial,CTS.next,table]
  simp [show ((3 : Fin 8).val)=3 from rfl] <;> decide +kernel

theorem single (b : Bool) (w : Word) :
    pops (letter b++w) 1=initial table (w++child b) := by
  cases b
  · exact lowStep w
  exact highStep w

theorem sweep (w v : Word) :
    pops (input w++v) w.length=initial table (v++children w) := by
  induction w generalizing v with
  | nil => rw [show children []=[] from rfl,List.append_nil];rfl
  | cons b w ih =>
    rw [List.length_cons,show input (b::w)=letter b++input w from rfl,
      List.append_assoc,Nat.add_comm,split _ _ _ _ (single _ _),List.append_assoc,
      ih,show children (b::w)=child b++children w from rfl,List.append_assoc]

theorem regenerated (w : Word) (i : Nat) :
    source w (w.length+i)=pops (children w) i := by
  have h := sweep w []
  rw [List.append_nil,List.nil_append] at h
  exact split _ _ _ _ h

theorem fresh (w : Word) :
    source w w.length=initial table (children w) := by
  exact regenerated w 0

end Rule30.Copper.Lyre
