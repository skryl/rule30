import Rule30.CopperDuoClock

/-! The first four commands write two zeros. Each subsequent input
pair writes a new pair. Two independent final bits come up for
inspection immediately before this fully generated suffix. -/
namespace Rule30.Copper.Duo
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock Top)
open Ruler (frame)
open DoubleTape (Returns)
open Loop (Setup)
open Pulse (Word)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age elapsed body)
open QueueVeto.Generated (detector)
open Loop (token pairs snoc sizePairs)
open Pad (program first second)
open Equal (pin roof west)

def repeats (n : Nat) := 2*(n+1)
def count (n : Nat) := 5+2*repeats n
def prefixWord (n : Nat) := false::true::false::true::(pairs (repeats n)++[false])
def input (n : Nat) (a b : Bool) := prefixWord n++[a,b]
def current (n : Nat) (a b : Bool) := state program (input n a b)
def rest (n : Nat) (a b : Bool) := a::b::false::false::pairs (repeats n)
def guard (w : Word) :=
  ∃u v z, w=u::v::false::false::true::false::true::false::z ∧ active u v
def guarded (s : CTS.Config program) := s.phase.val=1 ∧ guard s.tape
def clear (s : CTS.Config program) := ¬CTS.halted s ∧ ¬guarded s

theorem firstClear (c : Bool) (w : Word) : clear (first (c::w)) :=
  ⟨fun h => List.cons_ne_nil _ _ h,fun h => (by decide : (0:Nat)≠1) h.1⟩

theorem secondClear (c : Bool) (w : Word) (g : ¬guard (c::w)) : clear (second (c::w)) :=
  ⟨fun h => List.cons_ne_nil _ _ h,fun h => g h.2⟩

variable (n : Nat) (a b : Bool)

theorem plenty : repeats n=2*n+1+1 := by unfold repeats;omega

theorem prefixLength : (prefixWord n).length=count n := by
  simp [prefixWord,count,sizePairs];omega

theorem sizeInput : (input n a b).length=count n+2 := by rw [input,List.length_append,prefixLength];rfl

theorem prep :
    current n a b 4=first (pairs (repeats n)++[false,a,b,false,false]) := by
  simp [current,state,input,prefixWord,iterateSource,first,CTS.initial,CTS.next,program,
    List.append_assoc]

theorem writing (j : Nat) (l : j≤repeats n) :
    current n a b (4+2*j)=first
      (pairs (repeats n-j)++false::a::b::false::false::pairs j) := by
  induction j with
  | zero =>
    rw [Nat.mul_zero,Nat.add_zero,Nat.sub_zero,pairs,prep]
  | succ j ih =>
    rw [Nat.mul_succ,←Nat.add_assoc,current,state,plus]
    change iterateSource CTS.next (current n a b (4+2*j)) _=_
    rw [ih (by omega),show repeats n-j=repeats n-(j+1)+1 by omega,pairs]
    have z : [true,false]=token := rfl
    simp [iterateSource,first,CTS.initial,CTS.next,program,List.append_assoc,z,snoc]

theorem justWritten (j : Nat) (l : j<repeats n) :
    current n a b (4+2*j+1)=second
      (false::(pairs (repeats n-(j+1))++false::a::b::false::false::pairs (j+1))) := by
  rw [current,successor,←current,writing _ _ _ _ (by omega),
    show repeats n-j=repeats n-(j+1)+1 by omega,pairs]
  have z : [true,false]=token := rfl
  simp [first,CTS.initial,second,Pad.target,CTS.next,program,List.append_assoc,z,snoc]

theorem generated : current n a b (count n)=second (rest n a b) := by
  rw [show count n=4+2*repeats n+1 by unfold count;omega,current,successor,←current,
    writing n a b _ (Nat.le_refl _),Nat.sub_self,pairs,List.nil_append]
  simp [first,CTS.initial,second,Pad.target,CTS.next,program,rest]

theorem marked : guarded (current n a b (count n)) ↔ active a b := by
  rw [generated]
  cases a <;> cases b <;> simp [guarded,guard,rest,plenty,pairs,second,Pad.target,active]

end Rule30.Copper.Duo
