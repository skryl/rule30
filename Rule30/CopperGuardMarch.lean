import Rule30.CopperGuardMeetLimit
import Rule30.CopperGuardTwoAlarm

/-!
A fixed six-rule program. After arbitrarily many real writes, two
executions reach their first simultaneous all-generated command.
The possible tapes are 01 (01)^(2n) and 11 (01)^(2n).
-/
namespace Rule30.Copper.GuardMarch
open Rotor.Front.Pair.Compass
open Pulse (Word)
open Queue.Flare.Focus.Path (state live plus successor)

def program : CTS.Program := ⟨6,by decide,fun i =>
  if i.val=0 then List.replicate 6 true else
  if i.val=2 then [true,true] else
  if i.val=5 then [false,true] else []⟩

def blocks : Nat → Word
  | 0 => []
  | n+1 => false::true::false::false::false::false::blocks n
def pairs : Nat → Word
  | 0 => []
  | n+1 => false::true::pairs n
def flag (b : Bool) : Word := if b then [true,false] else []
def lead (n : Nat) : Word := false::false::true::false::blocks (2*n)
def input (n : Nat) (b : Bool) := lead n++flag b
def count (n : Nat) := 6+6*(2*n)
def finish (n : Nat) := count n+6*n+2
def produced (n : Nat) (b : Bool) := b::true::pairs (2*n)

def cfg (k : Nat) (w : Word) : CTS.Config program :=
  ⟨⟨k%6,Nat.mod_lt _ (by decide)⟩,w⟩
def current (n : Nat) (b : Bool) := state program (input n b)

theorem lengthBlocks (n : Nat) : (blocks n).length=6*n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [blocks,ih,Nat.mul_succ]

theorem lengthInput (n : Nat) :
    (input n false).length+2=count n ∧ (input n true).length=count n := by
  simp [input,lead,flag,count,lengthBlocks];omega

theorem snoc (n : Nat) : pairs n++[false,true]=pairs (n+1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pairs,List.cons_append,List.cons_append,ih]
    rfl

private theorem four : (4:Fin 6).val=4 := rfl
private theorem five : (5:Fin 6).val=5 := rfl

theorem front (n : Nat) (b : Bool) :
    current n b 4=cfg 4 (blocks (2*n)++flag b++[true,true]) := rfl

theorem block (w : Word) :
    iterateSource CTS.next (cfg 4 (false::true::false::false::false::false::w)) 6=
      cfg 4 (w++[false,true]) := by
  simp [iterateSource,cfg,CTS.next,program,four,five]
  apply Fin.ext
  rfl

theorem writing (n : Nat) (b : Bool) (i : Nat) (a : i≤2*n) :
    current n b (4+6*i)=
      cfg 4 (blocks (2*n-i)++flag b++[true,true]++pairs i) := by
  induction i with
  | zero =>
    rw [Nat.mul_zero,Nat.add_zero,Nat.sub_zero,pairs,List.append_nil,front]
  | succ i ih =>
    rw [Nat.mul_succ,←Nat.add_assoc,current,state,plus]
    change iterateSource CTS.next (current n b (4+6*i)) 6=_
    rw [ih (by omega),show 2*n-i=2*n-(i+1)+1 by omega,blocks]
    simp only [List.cons_append,block,List.append_assoc,snoc]

theorem command (n : Nat) (b : Bool) (i : Nat) (a : i<2*n) :
    ∃ w, current n b (4+6*i+1)=cfg 5 (true::w) ∧
      current n b (4+6*i+1+1)=cfg 0 (w++[false,true]) := by
  rw [current,successor,successor,successor]
  change ∃ w, CTS.next (current n b (4+6*i))=cfg 5 (true::w) ∧
      CTS.next (CTS.next (current n b (4+6*i)))=_
  rw [writing n b i (by omega),show 2*n-i=2*n-(i+1)+1 by omega,blocks]
  simp [iterateSource,cfg,CTS.next,program,four,five]

theorem generated (n : Nat) (b : Bool) :
    current n b (count n)=cfg 0 (produced n b) := by
  rw [show count n=4+6*(2*n)+2 by unfold count;omega,current,state,plus]
  change iterateSource CTS.next (current n b (4+6*(2*n))) 2=_
  rw [writing n b (2*n) (Nat.le_refl _),Nat.sub_self,blocks,List.nil_append]
  cases b <;> simp [iterateSource,cfg,CTS.next,program,four,five,flag,produced,snoc,pairs]

end Rule30.Copper.GuardMarch
