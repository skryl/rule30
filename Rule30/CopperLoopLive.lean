import Rule30.CopperLoopSource

/-! All generated ones are consumed at phase zero on the short input.
One extra zero switches the entire run to permanent regeneration. -/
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

variable (n : Nat) (b : Bool)

theorem abundant : writes n=(147+n)+1+1 := by unfold writes;omega

theorem marked : guarded (current n false (count n)) := by
  rw [generated,abundant]
  exact ⟨rfl,rfl⟩

theorem alive : live program (input n b) (count n+1) := by
  intro i l
  rcases Nat.eq_or_lt_of_le (show i≤count n by omega) with rfl|h
  · rw [←current,generated,abundant]
    cases b <;> exact fun g => List.cons_ne_nil _ _ g
  exact (beforeMark n b i h).1

theorem consuming (j : Nat) (l : j≤writes n) :
    current n false (count n+2*j)=first (pairs (writes n-j)) := by
  induction j with
  | zero => rw [Nat.mul_zero,Nat.add_zero,generated,Nat.sub_zero];rfl
  | succ j ih =>
    rw [Nat.mul_succ,←Nat.add_assoc,current,state,plus]
    change iterateSource CTS.next (current n false (count n+2*j)) _=_
    rw [ih (by omega),show writes n-j=writes n-(j+1)+1 by omega,pairs]
    simp [iterateSource,first,CTS.next,CTS.initial,program]

theorem drained : CTS.halted (current n false (count n+2*writes n)) := by
  rw [consuming n _ (Nat.le_refl _),Nat.sub_self]
  rfl

theorem regenerate (j : Nat) : CTS.next (second (pairs (j+1)))=first (false::pairs (j+1)) := by
  simp [pairs,first,second,CTS.initial,CTS.next,program,snoc]

theorem productive (j : Nat) :
    current n true (count n+1+2*j)=second (pairs (writes n)) := by
  induction j with
  | zero =>
    rw [Nat.mul_zero,Nat.add_zero,current,successor,←current,generated]
    rfl
  | succ j ih =>
    rw [Nat.mul_succ,←Nat.add_assoc,current,state,plus]
    change iterateSource CTS.next (current n true (count n+1+2*j)) _=_
    rw [ih,abundant]
    rw [iterateSource,regenerate];rfl

theorem continuing (i : Nat) : clear (current n true i) := by
  by_cases h : i<count n
  · exact beforeMark n true i h
  by_cases p : i=count n
  · rw [p,generated];exact initialLow ..
  let j := (i-(count n+1))/2
  have z : i=count n+1+2*j ∨ i=count n+1+2*j+1 := by unfold j;omega
  rcases z with r|r
  · rw [r,productive,abundant];exact otherPhase ..
  rw [r,current,successor,←current,productive,abundant,regenerate]
  exact initialLow ..

theorem outcome :
    (Halts CTS.next CTS.halted (first (input n b)) ↔ b=false) ∧
    (Halts CTS.next guarded (first (input n b)) ↔ b=false) := by
  cases b
  · exact ⟨iff_of_true ⟨_,drained n⟩ rfl,iff_of_true ⟨_,marked n⟩ rfl⟩
  exact ⟨iff_of_false (fun ⟨i,h⟩ => (continuing n i).1 h) (by decide),
    iff_of_false (fun ⟨i,h⟩ => (continuing n i).2 h) (by decide)⟩

end Rule30.Copper.Loop
