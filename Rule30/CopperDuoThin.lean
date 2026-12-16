import Rule30.CopperDuoLive

/-! The two-ones guard cannot appear after the quiet tape shrinks to one high. -/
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

private theorem nonincreasing (s : CTS.Config program) :
    (CTS.next s).tape.count true ≤ s.tape.count true := by
  cases s with
  | mk p w =>
    cases w with
    | nil => exact Nat.le_refl _
    | cons b w =>
      cases b
      · simp [CTS.next]
      simp [CTS.next,List.count_append,program]
      split <;> simp

theorem thin {s : CTS.Config program} (h : s.tape.count true≤1) : ¬guarded s := by
  rintro ⟨_,u,v,z,g,_⟩
  rw [g] at h
  simp [List.count_cons] at h
  omega

private theorem noHigh (j : Nat) : (zeros j).count true=0 := by
  induction j with
  | zero => rfl
  | succ j ih => simpa [zeros,List.replicate_succ] using ih

variable (n : Nat)

theorem reducedClear (i : Nat) (l : reduced n≤i) : ¬guarded (current n true true i) := by
  apply thin
  induction l with
  | refl =>
    rw [lastPair]
    simp [second,noHigh]
  | step l ih =>
    rw [current,successor]
    exact Nat.le_trans (nonincreasing _) ih

private theorem pairGuard (m j : Nat) :
    ¬guard (pairs m++(output true true++zeros j)) := by
  match m with
  | 0 =>
    have u : ¬guarded (second (pairs 0++(output true true++zeros j))) :=
      thin (by simp [pairs,second,output,token,noHigh])
    exact fun g => u ⟨rfl,g⟩
  | 1 => simp [pairs,output,token,guard]
  | m+2 => simp [pairs,guard]

theorem sweepClear (i : Nat) (e : turn n≤i) (l : i<reduced n) :
    ¬guarded (current n true true i) := by
  unfold reduced at l
  let j := (i-turn n)/2
  have d : i=turn n+2*j ∨ i=turn n+2*j+1 := by unfold j;omega
  rcases d with f|f
  · rw [f,afterTurn _ _ _ _ (by omega)]
    exact fun g => pairGuard _ _ g.2
  rw [f,current,successor,←current,afterTurn _ _ _ _ (by omega),
    show repeats n-j=repeats n-(j+1)+1 by omega,pairs]
  simp [guarded,CTS.next,second,Pad.target,program]

end Rule30.Copper.Duo
