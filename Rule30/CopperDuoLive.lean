import Rule30.CopperDuoDrain

/-! On 11 a surviving pair writes itself every two commands. -/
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

private theorem rewind (n : Nat) :
    iterateSource CTS.next (first (zeros (2*n)++token)) (2*n)=first token := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ,zeros,List.replicate_succ,List.replicate_succ,
      Nat.add_comm (2*n),plus]
    simpa [iterateSource,first,CTS.initial,CTS.next,program,zeros] using ih

private theorem permanent {s : CTS.Config program} {i j : Nat} (l : i≤j)
    (h : CTS.halted (iterateSource CTS.next s i)) :
    CTS.halted (iterateSource CTS.next s j) := by
  rw [show j=i+(j-i) by omega,plus]
  generalize e : iterateSource CTS.next s i=v at *
  have u : CTS.next v=v := by
    cases v with
    | mk p w =>
      change w=[] at h
      rw [h]
      rfl
  induction (j-i) with
  | zero => exact h
  | succ m ih => rw [iterateSource,u];exact ih

def reduced (n : Nat) := turn n+2*repeats n
def recycle (n : Nat) := reduced n+3+repeats n

variable (n : Nat)

theorem lastPair : current n true true (reduced n)=
    second (false::true::false::zeros (repeats n)) := by
  rw [reduced,afterTurn _ _ _ _ (Nat.le_refl _),Nat.sub_self]
  rfl

theorem kept : current n true true (recycle n)=first token := by
  rw [recycle,current,state,plus,plus]
  change iterateSource CTS.next (iterateSource CTS.next (current n true true (reduced n)) 3) _=_
  rw [lastPair]
  simpa [iterateSource,second,Pad.target,CTS.next,program,first,CTS.initial,token,repeats] using rewind (n+1)

theorem cycle (j : Nat) : current n true true (recycle n+2*j)=first token := by
  induction j with
  | zero => exact kept n
  | succ j ih =>
    rw [Nat.mul_succ,←Nat.add_assoc,current,state,plus]
    change iterateSource CTS.next (current n true true (recycle n+2*j)) 2=_
    rw [ih]
    rfl

theorem productive (i : Nat) : ¬CTS.halted (current n true true i) := by
  intro h
  have a : CTS.halted (current n true true (recycle n+2*i)) := permanent (by omega) h
  rw [cycle] at a
  exact List.cons_ne_nil _ _ a

end Rule30.Copper.Duo
