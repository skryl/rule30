import Rule30.TagRelayApexShuttleLoop
import Rule30.ForwardLoomBobbinCompare

/-! Reading X/Y records from the right. The first Y encountered
sets the second pending residue. The next Y sets the first. The
ordinals alone determine these residues when #X is 4 modulo five. -/
namespace Rule30.TagRelay.Apex.Pin.Shuttle.Load
open ForwardLoom.Bobbin
open Fifo (Digit State phase count)
open HiddenTile.Ivy.Fifo (Word line)

def zeros (n : Nat) : Word := List.replicate n false
def records (l m r : Nat) := zeros l ++ true::(zeros m ++ true::zeros r)
def first (j : Nat) : Digit := 2-phase j
def second (j : Nat) : Digit := 1-phase j

def Fits (l m r : Nat) :=
  phase (l+m+r)=4 ∧
  (first (r+1+m)=1 ∨ first (r+1+m)=2 ∨ first (r+1+m)=4) ∧
  (second r=1 ∨ second r=2)

def output (m r : Nat) : State := ⟨0,[first (r+1+m),second r]⟩

theorem zeros_length (n : Nat) : (zeros n).length=n := List.length_replicate

theorem length (l m r : Nat) : (records l m r).length=l+m+r+2 := by
  simp [records,zeros]
  omega

theorem reverse (l m r : Nat) : (records l m r).reverse=records r m l := by
  simp [records,zeros,List.append_assoc]

theorem plus (a b : Nat) : phase (a+b)=phase a+phase b := by
  apply Fin.ext
  change (a+b)%5=(a%5+b%5)%5
  exact Nat.add_mod a b 5

theorem prefix_count (q : Digit) (n : Nat) (u : Word) :
    count q (zeros n++u)=count (q+phase n) u := by
  induction n generalizing q with
  | zero => rw [show q+phase 0=q by decide +revert];rfl
  | succ n ih =>
    rw [zeros,List.replicate_succ,List.cons_append,Fifo.count,←zeros,ih,Fifo.phase.add]
    rw [show q+1+phase n=q+(phase n+1) from
      (by decide +kernel : ∀a b : Digit,a+1+b=a+(b+1)) q (phase n)]

theorem counted {l m r : Nat} (a : Fits l m r) :
    count 1 (records l m r)=output m r := by
  rw [records,prefix_count,Fifo.count,prefix_count,Fifo.count,←List.append_nil (zeros r),
    prefix_count,Fifo.count]
  have h := a.1
  rw [plus,plus] at h
  have g := (by decide +kernel : ∀x y z : Digit,x+y+z=4 →
      1+x+y+z=0 ∧ 1+x+1=2-(z+1+y) ∧ 1+x+y+1=1-z)
    (phase l) (phase m) (phase r) h
  rw [output,first,second,plus,plus,show phase 1=1 from rfl,g.1,g.2.1,g.2.2]
  rfl

theorem transduced {l m r : Nat} (a : Fits l m r) :
    Fifo.turns (Fifo.scan 0 (Fifo.load (records l m r))) 2=output m r :=
  (Fifo.transduction _).trans (counted a)

theorem equivalent {l m r : Nat} (a : Fits l m r) :
    (∃t,line source (Fifo.load (records l m r)) t=[]) ↔
      ∃n,(pops (output m r) n).ones=[] := by
  rw [Fifo.halt,Fifo.Depth.drop _ 2,transduced a,Shuttle.equivalent]

end Rule30.TagRelay.Apex.Pin.Shuttle.Load
