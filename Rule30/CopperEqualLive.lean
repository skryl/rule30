import Rule30.CopperEqualSource

/-! On the active branch all generated pairs become lone zeros.
The preliminary zero written on the other branch shifts the
remaining pairs into a productive two-command cycle. -/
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

variable (n : Nat) (b : Bool)

theorem consuming (j : Nat) (l : j≤writes n) :
    current n false (count n+2*j)=
    second (pairs (writes n-j)++List.replicate j false) := by
  induction j with
  | zero => rw [Nat.mul_zero,Nat.add_zero,generated,Nat.sub_zero];simp [flag]
  | succ j ih =>
    rw [Nat.mul_succ,←Nat.add_assoc,current,state,plus]
    change iterateSource CTS.next (current n false (count n+2*j)) _=_
    rw [ih (by omega),show writes n-j=writes n-(j+1)+1 by omega,pairs]
    have v : List.replicate (j+1) false=List.replicate j false++[false] := by
      exact List.replicate_succ'
    simp [iterateSource,second,Pad.target,CTS.next,program,List.append_assoc,v]

private theorem zeros (r : Nat) (p : Fin program.size) :
    CTS.halted (iterateSource CTS.next
      (⟨p,List.replicate r false⟩ : CTS.Config program) r) := by
  induction r generalizing p with
  | zero => rfl
  | succ r ih =>
    rw [List.replicate_succ,iterateSource]
    exact ih _

theorem drained : CTS.halted (current n false (count n+2*writes n+writes n)) := by
  rw [current,state,plus]
  change CTS.halted (iterateSource CTS.next (current n false (count n+2*writes n)) _)
  rw [consuming n _ (Nat.le_refl _),Nat.sub_self,pairs,List.nil_append]
  exact zeros _ _

theorem regenerate (j : Nat) : CTS.next (first (pairs (j+1)))=second (false::pairs (j+1)) := by
  have z : [true,false]=token := rfl
  simp [pairs,first,second,Pad.target,CTS.initial,CTS.next,program,z,snoc]

theorem productive (j : Nat) :
    current n true (count n+1+2*j)=first (pairs (writes n)) := by
  induction j with
  | zero =>
    rw [Nat.mul_zero,Nat.add_zero,current,successor,←current,generated]
    simp [second,first,flag,Pad.target,CTS.initial,CTS.next,program]
  | succ j ih =>
    rw [Nat.mul_succ,←Nat.add_assoc,current,state,plus]
    change iterateSource CTS.next (current n true (count n+1+2*j)) _=_
    rw [ih,abundant,iterateSource,regenerate]
    simp [iterateSource,first,second,Pad.target,CTS.initial,CTS.next,program]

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

end Rule30.Copper.Equal
