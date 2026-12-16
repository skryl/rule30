import Rule30.CopperEqualAlarm

/-! Fixed rules (10, 0) and input 0 b (10)^r 0. The second command
selects a real write. After r further writes, the first fully
generated tape begins 101 precisely when b was zero. -/
namespace Rule30.Copper.Equal
open Rotor.Front.Pair.Compass

open Queue.Fast (Clock Top)
open Ruler (frame)
open DoubleTape (Returns)
open Loop (Setup)
open Pulse (Word)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age elapsed body)
open QueueVeto.Generated (detector)
open Loop (token pairs writes abundant snoc sizePairs flag)
open Pad (program first second)

def count (n : Nat) := 3+2*writes n
def input (n : Nat) (b : Bool) := false::b::(pairs (writes n)++[false])
def current (n : Nat) (b : Bool) := state program (input n b)
def guarded (s : CTS.Config program) :=
  s.phase.val=1 ∧ s.tape.take 3=[true,false,true]
def clear (s : CTS.Config program) := ¬CTS.halted s ∧ ¬guarded s

theorem otherPhase (a : Bool) (w : Word) : clear (first (a::w)) :=
  ⟨fun h => List.cons_ne_nil _ _ h,fun h => (by decide : (0:Nat)≠1) h.1⟩

theorem initialLow (w : Word) : clear (second (false::w)) :=
  ⟨fun h => List.cons_ne_nil _ _ h,fun h => Bool.false_ne_true (List.cons.inj h.2).1⟩

variable (n : Nat) (b : Bool)

theorem sizeInput : (input n b).length=count n := by
  simp [input,count,sizePairs];omega

theorem firstChoice : current n b 2=first (pairs (writes n)++false::flag b) := by
  cases b <;> simp [current,state,input,iterateSource,first,CTS.initial,CTS.next,program,flag]

theorem writing (j : Nat) (l : j≤writes n) :
    current n b (2+2*j)=first (pairs (writes n-j)++false::(flag b++pairs j)) := by
  induction j with
  | zero =>
    rw [Nat.mul_zero,Nat.add_zero,Nat.sub_zero,pairs,List.append_nil,firstChoice]
  | succ j ih =>
    rw [Nat.mul_succ,←Nat.add_assoc,current,state,plus]
    change iterateSource CTS.next (current n b (2+2*j)) _=_
    rw [ih (by omega),show writes n-j=writes n-(j+1)+1 by omega,pairs]
    have z : [true,false]=token := rfl
    simp [iterateSource,first,CTS.initial,CTS.next,program,List.append_assoc,z,snoc]

theorem justWritten (j : Nat) (l : j<writes n) :
    current n b (2+2*j+1)=second
      (false::(pairs (writes n-(j+1))++false::(flag b++pairs (j+1)))) := by
  rw [current,successor,←current,writing _ _ _ (by omega),
    show writes n-j=writes n-(j+1)+1 by omega,pairs]
  have z : [true,false]=token := rfl
  simp [first,CTS.initial,second,Pad.target,CTS.next,program,List.append_assoc,z,snoc]

theorem generated : current n b (count n)=second (flag b++pairs (writes n)) := by
  rw [show count n=2+2*writes n+1 by unfold count;omega,current,successor,←current,
    writing n b _ (Nat.le_refl _),Nat.sub_self,pairs,List.nil_append]
  simp [first,CTS.initial,second,Pad.target,CTS.next,program]

theorem beforeMark (i : Nat) (l : i<count n) : clear (current n b i) := by
  by_cases e : i<2
  · rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
    · exact otherPhase ..
    refine ⟨fun h => List.cons_ne_nil _ _ h,?_⟩
    intro h
    have a : (b::(pairs (writes n)++[false])).take 3=[true,false,true] := h.2
    rw [abundant] at a
    cases b
    · exact (by decide : [false,true,false]≠[true,false,true]) a
    exact (by decide : [true,true,false]≠[true,false,true]) a
  let j := (i-2)/2
  have d : i=2+2*j ∨ i=2+2*j+1 := by unfold j;omega
  unfold count at l
  rcases d with f|f
  · rw [f,writing _ _ _ (by omega)]
    cases writes n-j with
    | zero => exact otherPhase ..
    | succ r => exact otherPhase ..
  rw [f,justWritten _ _ _ (by omega)]
  exact initialLow ..

theorem marked : guarded (current n false (count n)) := by
  rw [generated,abundant]
  exact ⟨rfl,rfl⟩

theorem alive : live program (input n b) (count n+1) := by
  intro i l
  rcases Nat.eq_or_lt_of_le (show i≤count n by omega) with rfl|h
  · rw [←current,generated,abundant]
    cases b <;> exact fun g => List.cons_ne_nil _ _ g
  exact (beforeMark n b i h).1

end Rule30.Copper.Equal
