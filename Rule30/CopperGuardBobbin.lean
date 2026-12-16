import Rule30.CopperGuardThreadResult
import Rule30.ForwardLoomBobbinCompare
import Rule30.CompassQueueMaskSearch
/-!
Independent X/Y choices with trailing zero. Each logical bit
uses exactly five records. Inert X blocks may surround them.
The fixed physical program is Bobbin itself.
-/
namespace Rule30.Copper.GuardBobbin
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word line tick takeOne)
open ForwardLoom.Bobbin (source X Y Logic.bit)
open ForwardLoom.Bobbin.Fifo
open Queue.Flare.Focus.Path (state live)
open Queue.Binary (age body)

def five (b : Bool) : Word := [b,b,b,b,b]
def blocks (w : Word) := w.flatMap five
def zeros (n : Nat) : Word := List.replicate n false
def pad (a b : Nat) (w : Word) := zeros a++w++zeros b
def records (a b : Nat) (w : Word) := blocks (pad a b w)++zeros 3
def input (a b : Nat) (w : Word) := load (records a b w)
def span (a b m : Nat) := 5*(a+m+b)+3
def K (n : Nat) := 10*n+1
def stops (v : Word) := ∃ t, line source v t=[]

theorem size (w : Word) : (blocks w).length=5*w.length := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    rw [blocks,List.flatMap_cons,←blocks,List.length_append,ih,List.length_cons,
      show (five c).length=5 from rfl];omega

theorem extent (a b : Nat) (w : Word) : (records a b w).length=span a b w.length := by
  simp [records,size,pad,zeros,span,Nat.add_assoc]

theorem width (a b : Nat) (w : Word) :
    (input a b w).length=5*span a b w.length+1 := by rw [input,load.length,extent]

theorem ones (w : Word) :
    count 1 (blocks w++zeros 3)=
      ⟨4,List.replicate (5*w.count true) 2⟩ := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    rw [blocks,List.flatMap_cons,←blocks,List.append_assoc,count.append,
      show (count 1 (five b)).write=1 by cases b <;> rfl,ih]
    cases b
    · simp [List.count_cons];rfl
    rw [List.count_cons,if_pos (by decide),Nat.mul_succ]
    rfl

theorem second (a b : Nat) (w : Word) :
    turns (scan 0 (input a b w)) 2=
      ⟨4,List.replicate (5*w.count true) 2⟩ := by
  rw [input,transduction,records,ones]
  simp [pad,zeros,List.count_replicate]

theorem stop (a b : Nat) (w : Word) : stops (input a b w) ↔ true∉w := by
  rw [stops,halt,Depth.drop _ 2,second]
  by_cases h : true∈w
  · have f : 0<w.count true := List.count_pos_iff.mpr h
    have v : Depth.Open (List.replicate (5*w.count true) 2) :=
      ⟨by simp;omega,fun d m => by
        have e := (List.mem_replicate.mp m).2
        rw [e];decide⟩
    exact iff_of_false (fun ⟨n,r⟩ => Depth.survives _ v n r) (fun g => g h)
  exact iff_of_true ⟨0,by rw [List.count_eq_zero.mpr h];rfl⟩ h

end Rule30.Copper.GuardBobbin
