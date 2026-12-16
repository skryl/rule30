import Rule30.CopperFlagPass

/-! The pair differs by a long extension which makes no writes. On the
short branch its place is occupied by a second pass through generated data. -/
namespace Rule30.Copper.Flag
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock Top)
open Ruler (frame)
open DoubleTape (Returns)
open Pulse (Word)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age elapsed body)

def cell : Word := [false,false,false,false,false,false,true]
def emit : Word := [true,false,false,false,false,false,false]
def blank : Word := [false,false,false,false,false,false,false]
def carrier : Word := [false,false,false,true,true,true,true]
def boot : Word := [false,false,true,false,false,false,true]++blank
def lead : Word := [true,true,true,false]
def pad : Word := [false,false,false,false]
def jump : Word := [true,false,false,false]
def program : CTS.Program :=
  ⟨7,by decide,fun i => match i.val with
    | 0 => cell
    | 1 => [false,false,false,true,true,true]
    | 2 => [true]
    | 5 => [false]
    | 6 => [true,true,false]
    | _ => []⟩

def cfg (i : Fin 7) (w : Word) : CTS.Config program := ⟨i,w⟩

def rep (x : Word) : Nat → Word
  | 0 => []
  | n+1 => x++rep x n

theorem snoc (x : Word) (n : Nat) : rep x n++x=rep x (n+1) := by
  induction n with
  | zero => simp [rep]
  | succ n ih => rw [rep,List.append_assoc,ih];rfl

theorem sizeRep (x : Word) (n : Nat) : (rep x n).length=x.length*n := by
  induction n with
  | zero => simp [rep]
  | succ n ih => rw [rep,List.length_append,ih,Nat.mul_succ,Nat.add_comm]

theorem erasedRep (n : Nat) : rep [] n=[] := by
  induction n <;> simp_all [rep]

theorem consume (i : Fin 7) (x y : Word)
    (h : ∀v,iterateSource CTS.next (cfg i (x++v)) 7=cfg i (v++y))
    (n : Nat) (w : Word) :
    iterateSource CTS.next (cfg i (rep x n++w)) (7*n)=cfg i (w++rep y n) := by
  induction n generalizing w with
  | zero => simp [rep,iterateSource]
  | succ n ih =>
    rw [Nat.mul_succ,Nat.add_comm (7*n),rep,List.append_assoc,plus,h,
      List.append_assoc,ih,List.append_assoc,rep]

def extension (n : Nat) (b : Bool) := if b then jump++rep blank n else []
def stem (n : Nat) := boot++rep emit n++pad
def input (n : Nat) (b : Bool) := stem n++extension n b
def data (n : Nat) := rep cell n
def made (n : Nat) := lead++data n
def produced (n : Nat) (b : Bool) := b::true::true::false::data n
def stage (n : Nat) := 14+7*n+4
def pass (n : Nat) := 4+7*n
def count (n : Nat) := stage n+pass n
def stop (n : Nat) := count n+pass n
def current (n : Nat) (b : Bool) := state program (input n b)
def guarded (s : CTS.Config program) := front s.tape
def detected (s : CTS.Config program) := carries s.tape

variable (n : Nat)
theorem lengthStem : (stem n).length=stage n := by
  simp [stem,stage,sizeRep,boot,emit,pad,blank];omega

theorem lengthMade : (made n).length=pass n := by
  simp [made,data,lead,sizeRep,cell,pass];omega

theorem lengthInput (b : Bool) :
    (input n b).length=stage n+(if b then pass n else 0) := by
  cases b <;> simp [input,lengthStem,extension,jump,sizeRep,blank,pass] <;> omega

theorem lengthProduced (b : Bool) : (produced n b).length=pass n := by
  simp [produced,data,sizeRep,cell,pass];omega

end Rule30.Copper.Flag
