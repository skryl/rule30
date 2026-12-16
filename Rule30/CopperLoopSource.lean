import Rule30.CopperLoopEncode

/-! A single cyclic tag program, with phase zero empty and phase one
appending 10. The two inputs make exactly the same writes until
all the source pairs have been consumed. -/
namespace Rule30.Copper.Loop
open Rotor.Front.Pair.Compass
open Queue.Tower.Sentry.Canal
open Queue.Fast (Clock Top)
open Ruler (frame)
open DoubleTape (Returns)
open Pulse (Word)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age elapsed body)
open QueueVeto.Generated (detector)

def token : Word := [true,false]
def pairs : Nat → Word
  | 0 => []
  | r+1 => true::false::pairs r

def program : CTS.Program := ⟨2,by decide,fun i => if i.val=0 then [] else token⟩
def first (w : Word) := CTS.initial program w
def second (w : Word) : CTS.Config program := ⟨⟨1,by decide⟩,w⟩
def flag (b : Bool) : Word := if b then [false] else []
def writes (n : Nat) := 149+n
def count (n : Nat) := 4+2*writes n
def input (n : Nat) (b : Bool) := true::false::false::(pairs (writes n)++false::flag b)
def current (n : Nat) (b : Bool) := state program (input n b)

def guarded (s : CTS.Config program) :=
  s.phase.val=0 ∧ s.tape.take 3=[true,false,true]
def clear (s : CTS.Config program) := ¬CTS.halted s ∧ ¬guarded s

theorem sizePairs (r : Nat) : (pairs r).length=2*r := by
  induction r with
  | zero => rfl
  | succ r ih => rw [pairs,List.length_cons,List.length_cons,ih,Nat.mul_succ]

theorem snoc (r : Nat) : pairs r++token=pairs (r+1) := by
  induction r with
  | zero => rfl
  | succ r ih => rw [pairs,List.cons_append,List.cons_append,ih];rfl

theorem initialLow (w : Word) : clear (first (false::w)) :=
  ⟨fun h => List.cons_ne_nil _ _ h,fun h => Bool.false_ne_true (List.cons.inj h.2).1⟩

theorem otherPhase (a : Bool) (w : Word) : clear (second (a::w)) :=
  ⟨fun h => List.cons_ne_nil _ _ h,fun h => (by decide : (1:Nat)≠0) h.1⟩

variable (n : Nat) (b : Bool)

theorem sizeInput : (input n b).length=count n+b.toNat := by
  simp only [input,count,List.length_cons,List.length_append,sizePairs]
  cases b <;> simp [flag,Bool.toNat] <;> omega

theorem writing (j : Nat) (l : j≤writes n) :
    current n b (3+2*j)=second (pairs (writes n-j)++false::(flag b++pairs j)) := by
  induction j with
  | zero =>
    rw [Nat.mul_zero,Nat.add_zero,Nat.sub_zero,pairs,List.append_nil]
    simp [current,state,input,iterateSource,CTS.next,second,CTS.initial,program]
  | succ j ih =>
    rw [Nat.mul_succ,←Nat.add_assoc,current,state,plus]
    change iterateSource CTS.next (current n b (3+2*j)) _=_
    rw [ih (by omega),show writes n-j=writes n-(j+1)+1 by omega,pairs]
    simp [iterateSource,second,CTS.next,program,List.append_assoc,snoc]

theorem justWritten (j : Nat) (l : j<writes n) :
    current n b (3+2*j+1)=first
      (false::(pairs (writes n-(j+1))++false::(flag b++pairs (j+1)))) := by
  rw [current,successor,←current,writing _ _ _ (by omega),
    show writes n-j=writes n-(j+1)+1 by omega,pairs]
  simp [first,CTS.initial,second,CTS.next,program,List.append_assoc,snoc]

theorem generated : current n b (count n)=first (flag b++pairs (writes n)) := by
  rw [show count n=3+2*writes n+1 by unfold count;omega,current,successor,←current,
    writing n b _ (Nat.le_refl _),Nat.sub_self,pairs,List.nil_append]
  simp [first,CTS.initial,second,CTS.next,program]

theorem beforeMark (i : Nat) (l : i<count n) : clear (current n b i) := by
  by_cases e : i<3
  · rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl
    · refine ⟨fun h => List.cons_ne_nil _ _ h,?_⟩
      intro h
      exact (by decide : [true,false,false]≠[true,false,true]) h.2
    · exact otherPhase ..
    have h : current n b 2=first (false::(pairs (writes n)++false::flag b)) := by
      simp [current,state,input,iterateSource,first,CTS.initial,CTS.next,program]
    rw [h];exact initialLow ..
  let j := (i-3)/2
  have d : i=3+2*j ∨ i=3+2*j+1 := by unfold j;omega
  unfold count at l
  rcases d with f|f
  · rw [f,writing _ _ _ (by omega)]
    cases writes n-j with
    | zero => exact otherPhase ..
    | succ r => exact otherPhase ..
  rw [f,justWritten _ _ _ (by omega)]
  exact initialLow ..

end Rule30.Copper.Loop
