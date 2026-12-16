import Rule30.CopperGuardBobbinLate

/-!
Two source sweeps on arbitrary Bobbin records. Each supplied
letter creates its swapped daughter, which in turn appends
one zero or the whole five-cell X record.
-/
namespace Rule30.Copper.GuardBobbin
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word line tick takeOne)
open ForwardLoom.Bobbin (source X Y Logic.bit)
open ForwardLoom.Bobbin.Fifo
open Queue.Flare.Focus.Path (state live)
open Queue.Binary (age body)

open ForwardLoom.Bobbin.Logic (bit)

def born (u : Word) := children (letters u)
def out (b : Bool) := if b then X else [false]
def cut (n : Nat) := 5*n+1

theorem bornLength (u : Word) : (born u).length=5*u.length := lettersLength _

theorem renderLength (u : Word) : (u.flatMap bit).length=5*u.length := by
  have a := load.length u
  rw [load,List.length_append,show [false].length=1 from rfl] at a
  omega

theorem bornAppend (u v : Word) : born (u++v)=born u++born v := by
  simp only [born,letters,List.map_append,children,List.flatMap_append]

theorem bornHead (b : Bool) (u : Word) : born (b::u)=bit (!b)++born u := by
  rw [born,letters,List.map_cons,children,List.flatMap_cons]
  cases b <;> rfl

theorem bornEnd (u : Word) (b : Bool) : born (u++[b])=born u++bit (!b) := by
  rw [bornAppend,bornHead,show born []=[] from rfl,List.append_nil]

theorem printedEnd (u : Word) (b : Bool) : printed (u++[b])=printed u++out b := by
  rw [printed,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil]
  rfl

theorem first (u v : Word) :
    line source (load (u++v)) (5*u.length)=load v++born u := by
  have h : line source (load (u++v)) 0=u.flatMap bit++load v := by
    change load (u++v)=_
    rw [load,List.flatMap_append,List.append_assoc]
    rfl
  have f := sweep h
  rw [renderLength,Nat.zero_add] at f
  have g := congrArg State.ones (ForwardLoom.Bobbin.Fifo.input u)
  rw [load,scan.append] at g
  have a : (scan 0 (u.flatMap bit)).ones=letters u := by
    have b (q : Digit) : (scan q [false]).ones=[] := by rfl
    rw [pre,b,List.append_nil] at g
    exact g
  rw [show ForwardLoom.Bobbin.Fifo.phase 0=0 from rfl,a] at f
  exact f

theorem firstAll (w : Word) :
    line source (load w) (cut w.length)=born w := by
  have e := produced (load w) 0
  change line source (load w) (0+(load w).length)=children (scan 0 (load w)).ones at e
  rw [ForwardLoom.Bobbin.Fifo.input,load.length,Nat.zero_add] at e
  exact e

theorem nextSweep (u v : Word) :
    line source (load (u++v)) (cut (u++v).length+5*u.length)=born v++printed u := by
  have a := firstAll (u++v)
  rw [bornAppend] at a
  have g := sweep a
  have c : ForwardLoom.Bobbin.Fifo.phase (cut (u++v).length)=1 := by
    apply Fin.ext
    change (5*(u++v).length+1)%5=1
    omega
  have h : scan 1 (born u)=⟨1,middle u⟩ := step1 _
  rw [bornLength,c,h] at g
  rw [←middlePrinted]
  exact g

end Rule30.Copper.GuardBobbin
