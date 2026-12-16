import Rule30.CopperGuardRetryMiss

/-!
A single program, increasingly many distinct generated onset times.
The quiet companion differs only by a suffix on the source input.
-/
namespace Rule30.Copper.GuardBatch
open Rotor.Front.Pair.Compass
open Pulse (Word)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age body)

def tag : Plan.Target where
  prog := ⟨3,by decide,fun i => if i.val=1 then [true,true,false] else []⟩
  mark := ⟨0,by decide⟩
  width := 3
  expands := by decide
  fits := by
    intro i
    change (if i.val=1 then [true,true,false] else []).length≤3
    split <;> decide

def zeros (r : Nat) : Word := List.replicate r false

def rep {α : Type} (x : List α) : Nat → List α
  | 0 => []
  | k+1 => x++rep x k

def writes (j : Nat) := 3*j+1
def pad (s j : Nat) := 18*(s-j)+2
def span (s j : Nat) := 3*j+3*writes j+pad s j
def volume (s n : Nat) := 9*s+6+3*n
def count (s n : Nat) := 27*s+13+3*n
def rank (s n : Nat) := 4*count s n
def skips (s n j : Nat) := volume s n-writes j
def head (s j : Nat) := span s j+3*writes j

def wordIn : Word := [false,true,false]
def wordOut : Word := [true,true,false]
def trainOut (j : Nat) := Siren.plain (rep wordOut (writes j))
def stem (s j : Nat) := zeros (3*j) ++ rep wordIn (writes j) ++ zeros (pad s j)
def tail (s n j : Nat) := true::zeros (count s n-span s j-1)
def source (s n j : Nat) (b : Bool) := stem s j ++ (if b then tail s n j else [])
def start (s n j : Nat) (b : Bool) := CTS.initial tag.prog (source s n j b)
def program := (Siren.target tag).prog
def input (s n j : Nat) (b : Bool) := Siren.encode (source s n j b)
def current (s n j : Nat) (b : Bool) := state program (input s n j b)

theorem copies {α : Type} (u : List α) (k : Nat) : (rep u k).length=k*u.length := by
  induction k with
  | zero => simp [rep]
  | succ k ih => rw [rep,List.length_append,ih,Nat.succ_mul,Nat.add_comm]

theorem shape (s j : Nat) (h : j≤s) :
    (stem s j).length=span s j ∧ span s j+6*j=18*s+5 := by
  constructor
  · simp [stem,copies,wordIn,zeros,span,Nat.mul_comm,Nat.add_assoc]
  unfold span pad writes
  omega

theorem timing (s n j : Nat) (h : j≤s) :
    head s j+skips s n j=count s n ∧
    writes j+skips s n j=volume s n ∧
    3*writes j<volume s n ∧
    5+3*n≤skips s n j ∧ span s j<count s n := by
  unfold head skips volume count span pad writes
  omega

theorem lengths (s n j : Nat) (h : j≤s) :
    (input s n j false).length=4*span s j ∧
    (input s n j true).length=rank s n := by
  have a := (timing s n j h).2.2.2.2
  simp [input,source,Siren.size,(shape s j h).1,tail,zeros,rank]
  omega

theorem separated (s i j : Nat) (h : i<j) (a : j≤s) :
    span s i+1=span s j+1+6*(j-i) := by
  have := (shape s i (by omega)).2
  have := (shape s j a).2
  omega

end Rule30.Copper.GuardBatch
