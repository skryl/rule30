import Rule30.CopperDuoSource

/-! The six generated guard bits cannot be confused with an earlier
window, including the last two input pairs before the read. -/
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

private theorem waitingGuard (m : Nat) (a b : Bool) (w : Word) :
    ¬guard (false::(pairs m++false::a::b::false::false::w)) := by
  match m with
  | 0 => simp [guard,pairs]
  | 1 => simp [guard,pairs]
  | m+2 => simp [guard,pairs]

variable (n : Nat) (a b : Bool)

theorem prepClear (i : Nat) (l : i<4) : clear (current n a b i) := by
  rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 by omega) with rfl|rfl|rfl|rfl
  · exact firstClear ..
  · change clear (second (true::false::true::((pairs (repeats n)++[false])++[a,b])))
    apply secondClear
    simp [guard]
  · have e : current n a b 2=first (false::true::(pairs (repeats n)++[false,a,b,false])) := by
      simp [current,state,input,prefixWord,iterateSource,first,CTS.initial,CTS.next,program,
        List.append_assoc]
    rw [e];exact firstClear ..
  have e : current n a b 3=second (true::(pairs (repeats n)++[false,a,b,false])) := by
    simp [current,state,input,prefixWord,iterateSource,second,Pad.target,CTS.initial,CTS.next,program,
      List.append_assoc]
  rw [e,plenty]
  apply secondClear
  simp [guard,pairs]

theorem beforeMark (i : Nat) (l : i<count n) : clear (current n a b i) := by
  by_cases e : i<4
  · exact prepClear _ _ _ _ e
  let j := (i-4)/2
  have d : i=4+2*j ∨ i=4+2*j+1 := by unfold j;omega
  unfold count at l
  rcases d with f|f
  · rw [f,writing _ _ _ _ (by omega)]
    cases repeats n-j with
    | zero => exact firstClear ..
    | succ r => exact firstClear ..
  rw [f,justWritten _ _ _ _ (by omega)]
  exact secondClear _ _ (waitingGuard _ _ _ _)

theorem alive : live program (input n a b) (count n+1) := by
  intro i l
  rcases Nat.eq_or_lt_of_le (show i≤count n by omega) with rfl|h
  · rw [←current,generated]
    exact fun g => List.cons_ne_nil _ _ g
  exact (beforeMark n a b i h).1

end Rule30.Copper.Duo
