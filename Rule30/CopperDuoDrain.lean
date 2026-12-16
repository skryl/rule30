import Rule30.CopperDuoGuard

/-! On 00, 01 and 10 the two selected appends leave a sequence of
pairs followed only by zeros. Every pair becomes one more zero. -/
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

def output (a b : Bool) : Word := (if a then [false] else [])++if b then token else []
def zeros (j : Nat) : Word := List.replicate j false
def turn (n : Nat) := count n+4

theorem sweep (r j : Nat) (u : Word) (l : j≤r) :
    iterateSource CTS.next (second (pairs r++u)) (2*j)=
    second (pairs (r-j)++(u++zeros j)) := by
  induction j with
  | zero => simp [iterateSource,zeros]
  | succ j ih =>
    rw [Nat.mul_succ,plus,ih (by omega),show r-j=r-(j+1)+1 by omega,pairs]
    have z : zeros (j+1)=zeros j++[false] := List.replicate_succ'
    simp [iterateSource,second,Pad.target,CTS.next,program,List.append_assoc,z]

private theorem emptyZeros (r : Nat) (p : Fin program.size) :
    CTS.halted (iterateSource CTS.next
      (⟨p,zeros r⟩ : CTS.Config program) r) := by
  induction r generalizing p with
  | zero => rfl
  | succ r ih =>
    rw [zeros,List.replicate_succ,iterateSource]
    exact ih _

theorem emptied (r m : Nat) :
    CTS.halted (iterateSource CTS.next (second (pairs r++zeros m)) (2*r+(m+r))) := by
  rw [plus,sweep r r _ (Nat.le_refl _),Nat.sub_self,pairs,List.nil_append,
    zeros,zeros,List.replicate_append_replicate]
  exact emptyZeros _ _

variable (n : Nat) (a b : Bool)

theorem changed : current n a b (turn n)=second (pairs (repeats n)++output a b) := by
  rw [turn,current,state,plus]
  change iterateSource CTS.next (current n a b (count n)) _=_
  rw [generated]
  cases a <;> cases b <;>
    simp [iterateSource,rest,second,Pad.target,CTS.next,program,output,token,List.append_assoc]

theorem afterTurn (j : Nat) (l : j≤repeats n) :
    current n a b (turn n+2*j)=
      second (pairs (repeats n-j)++(output a b++zeros j)) := by
  rw [current,state,plus]
  change iterateSource CTS.next (current n a b (turn n)) _=_
  rw [changed]
  exact sweep _ _ _ l

theorem drained (h : active a b) :
    Halts CTS.next CTS.halted (first (input n a b)) := by
  obtain ⟨r,m,e⟩ : ∃r m,pairs (repeats n)++output a b=pairs r++zeros m := by
    cases a <;> cases b
    · exact ⟨repeats n,0,rfl⟩
    · exact ⟨repeats n+1,0,by rw [show zeros 0=[] from rfl,List.append_nil];exact snoc _⟩
    · exact ⟨repeats n,1,rfl⟩
    contradiction
  refine ⟨turn n+(2*r+(m+r)),?_⟩
  rw [plus]
  change CTS.halted (iterateSource CTS.next (current n a b (turn n)) _)
  rw [changed,e]
  exact emptied r m

end Rule30.Copper.Duo
