import Rule30.QueueVetoCompareResult
import Rule30.ForwardLoomBobbinClashResult

/-! A Bobbin equality comparison. Paired deadline tests create
survivors on disagreement. Dual tests supply only disappearing
extra symbols on agreement, balancing a later tape length. -/
namespace Rule30.QueueVeto.Clash
open Compare (Pairs same Board)
open HiddenTile.Ivy.Fifo (Word)
open ForwardLoom.Bobbin (X Y)
open ForwardLoom.Bobbin.Fifo (State Digit Tape scan children send phase sweep printed load turn turns)
open ForwardLoom.Bobbin.Fifo.Clash (nums chunk tags)
open Rotor.Front.Pair.Compass.Queue.Binary (age body)
open Bobbin (program)
set_option maxRecDepth 8192

def bad : Pairs → Nat
  | [] => 0
  | (a,b)::ps => (a != b).toNat+bad ps

theorem measure (ps : Pairs) : bad ps≤ps.length ∧ (same ps=true ↔ bad ps=0) := by
  induction ps with
  | nil => exact ⟨Nat.le_refl _,by decide⟩
  | cons p ps ih =>
    obtain ⟨a,b⟩ := p
    rw [List.length_cons,same,bad,Bool.and_eq_true,ih.2]
    cases a <;> cases b <;> simp <;> omega

def rep {α : Type} (x : List α) : Nat → List α
  | 0 => []
  | n+1 => x++rep x n

theorem repeated {α : Type} (x : List α) (n : Nat) : (rep x n).length=x.length*n := by
  induction n with
  | zero => simp [rep]
  | succ n ih => rw [rep,List.length_append,ih,Nat.mul_succ,Nat.add_comm]

def low (n : Nat) : Word := List.replicate n false
def threes (n : Nat) : Word := List.replicate n true
def many (d : Digit) (n : Nat) : Tape := List.replicate n d

theorem sameCount {α : Type} (x : α) (m n : Nat) :
    List.replicate m x++List.replicate n x=List.replicate (m+n) x := by
  induction m with
  | zero => simp
  | succ m ih => rw [List.replicate_succ,List.cons_append,ih,Nat.succ_add,List.replicate_succ]

theorem sum (d : Digit) (m n : Nat) :
    many d m++many d n=many d (m+n) := sameCount _ _ _

theorem lowSum (m n : Nat) : low m++low n=low (m+n) :=
  sameCount _ _ _

theorem numsAppend (u v : Word) : nums (u++v)=nums u++nums v := List.map_append

theorem numsRep (u : Word) (n : Nat) : nums (rep u n)=rep (nums u) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [rep,numsAppend,ih,rep]

theorem childrenAppend (u v : Tape) :
    children (u++v)=children u++children v := List.flatMap_append

theorem childrenRep (u : Tape) (n : Nat) : children (rep u n)=rep (children u) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [rep,childrenAppend,ih,rep]

theorem copies (d : Digit) (k n : Nat) : rep (many d k) n=many d (k*n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [rep,ih,sum,Nat.mul_succ,Nat.add_comm]

structure Step (x y : Tape) (k : Nat) : Prop where
  run : send 0 x=⟨0,y⟩
  amount : (children x).length=k

namespace Step
variable {x y v z : Tape} {k n : Nat}

theorem empty : Step [] [] 0 := ⟨rfl,rfl⟩

theorem append (h : Step x y k) (g : Step v z n) : Step (x++v) (y++z) (k+n) := by
  refine ⟨?_,by rw [childrenAppend,List.length_append,h.amount,g.amount]⟩
  rw [ForwardLoom.Bobbin.Fifo.send.append,h.run]
  change ForwardLoom.Bobbin.Fifo.pre y (send 0 v)=_
  rw [g.run];rfl

theorem manySteps (h : Step x y k) (m : Nat) : Step (rep x m) (rep y m) (k*m) := by
  induction m with
  | zero => exact empty
  | succ m ih =>
    rw [rep,rep,Nat.mul_succ,Nat.add_comm]
    exact h.append ih

end Step

def alarm (a b : Bool) : Word :=
  (if a then threes 24 else rep (chunk true) 4)++
  (if b then rep (chunk true) 5 else threes 30)++
  (if a then threes 6 else chunk true)

def balance (a b : Bool) : Word :=
  chunk true++(if a then chunk true else threes 6)++
  (if b then rep (chunk false) 5 else threes 30)++
  (if a then rep (chunk true) 4 else threes 24)++rep (chunk true) 4

def primary (p : Bool × Bool) := alarm p.1 (!p.2)++alarm (!p.1) p.2
def backing (p : Bool × Bool) := balance p.1 p.2++balance (!p.1) (!p.2)
def marker := balance true true
def packet := many 3 2++many 2 5++many 3 8

def headBlock (p : Bool × Bool) :=
  if p.1==p.2 then many 3 10
  else if p.1 then many 2 5++many 3 5 else many 3 5++many 2 5

def tailBlock (p : Bool × Bool) :=
  if p.1==p.2 then
    if p.1 then packet++many 3 5 else many 3 5++packet
  else many 3 20

end Rule30.QueueVeto.Clash
