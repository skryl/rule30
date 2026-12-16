import Rule30.CompassQueueFlareResendDrainResult
import Rule30.CompassQueueFlareDispatchCode

/-! The Drain table (10, 0) with an arbitrary number of writes.
One extra input zero changes the phase of a generated high.
That high appends either the final zero or another live pair. -/
namespace Rule30.Coupler.Tide
open Rotor.Front.Pair.Compass
open Queue
open Queue.Fast (Clock Top)
open Queue.Flare
open Queue.Flare.Resend.Drain (program)
open Queue.Flare.Focus.Path (state successor live plus)
open Pulse (Word)
open CTS (initial next halted)
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
set_option Elab.async false


def head0 (w : Word) := initial program w
def head1 (w : Word) : CTS.Config program := ⟨⟨1,by decide⟩,w⟩

def pairs : Nat → Word
  | 0 => []
  | j+1 => false::true::pairs j

def zeros (j : Nat) := List.replicate j false
def tail (b : Bool) : Word := if b then [true] else [true,false]
def tape (n : Nat) (b : Bool) := pairs (2*n)++tail b
def source (n : Nat) (b : Bool) := state program (tape n b)
def high (n : Nat) := 6*n+1
def last (n : Nat) := high n+2
def finish (n : Nat) := high n+3

theorem size (j : Nat) : (pairs j).length=2*j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [pairs,List.length_cons,List.length_cons,ih];omega

theorem pass (j : Nat) (w : Word) :
    state program (pairs j++w) (2*j)=head0 (w++zeros j) := by
  induction j generalizing w with
  | zero => simp [pairs,zeros,state,iterateSource,head0]
  | succ j ih =>
    have e : iterateSource next (head0 (pairs (j+1)++w)) 2=
        head0 (pairs j++(w++[false])) := by
      simp [iterateSource,head0,initial,next,program,pairs]
    rw [state,show 2*(j+1)=2+2*j by omega,plus]
    change iterateSource next (iterateSource next (head0 _) 2) _=_
    rw [e]
    change state program (pairs j++(w++[false])) _=_
    rw [ih,List.append_assoc,zeros,zeros,List.replicate_succ]
    rfl

theorem drainPairs (j : Nat) (w : Word) :
    iterateSource next (head1 (zeros (2*j)++w)) (2*j)=head1 w := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [show 2*(j+1)=2+(2*j) by omega,plus,zeros,show 2+2*j=2*j+1+1 by omega,
      List.replicate_succ,List.replicate_succ]
    simpa [iterateSource,head1,next,zeros] using ih

variable (n : Nat) (b : Bool)

theorem gap : tape n false=tape n true++[false] := by
  rw [tape,tape,List.append_assoc]
  rfl

theorem length : (tape n true).length=4*n+1 := by
  rw [tape,List.length_append,size,show (tail true).length=1 by rfl];omega

theorem step (i : Nat) : source n b (i+1)=next (source n b i) := successor ..

theorem slot (i : Nat) (h : i<2*n) :
    ∃ w, source n b (2*i)=head0 (false::true::w) ∧
      source n b (2*i+1)=head1 (true::w) ∧
      source n b (2*i+2)=head0 (w++[false]) := by
  have cut (i j : Nat) : pairs (i+j)=pairs i++pairs j := by
    induction i with
    | zero => rw [Nat.zero_add];rfl
    | succ i ih => rw [Nat.succ_add,pairs,ih];rfl
  have v : source n b (2*i)=
      head0 (false::true::((pairs (2*n-i-1)++tail b)++zeros i)) := by
    rw [source,tape,show 2*n=i+(2*n-i-1+1) by omega,cut,List.append_assoc,pass,pairs]
    simp only [show i+(2*n-i-1+1)=2*n by omega]
    rfl
  exact ⟨_,v,by rw [step,v];rfl,by rw [step,step,v];simp [next,head0,initial,program]⟩

theorem ordinary : source n b (4*n)=head0 (tail b++zeros (2*n)) := by
  rw [source,tape,show 4*n=2*(2*n) by omega,pass]

theorem appended :
    source n true (4*n+1)=head1 (zeros (2*n)++[true,false]) ∧
    source n false (4*n+1)=head1 (false::(zeros (2*n)++[true,false])) := by
  rw [step,step,ordinary,ordinary]
  exact ⟨rfl,rfl⟩

theorem generated :
    source n true (high n)=head1 [true,false] ∧
    source n false (high n)=head1 [false,true,false] := by
  have e (b : Bool) : source n b (high n)=
      iterateSource next (source n b (4*n+1)) (2*n) := by
    rw [source,state,show high n=4*n+1+2*n by unfold high;omega,plus]
    rfl
  have g : false::(zeros (2*n)++[true,false])=zeros (2*n)++[false,true,false] := by
    rw [←List.cons_append,zeros,←List.replicate_succ,
      List.replicate_succ',List.append_assoc]
    rfl
  rw [e,e,(appended n).1,(appended n).2,g,drainPairs,drainPairs]
  exact ⟨rfl,rfl⟩

end Rule30.Coupler.Tide
