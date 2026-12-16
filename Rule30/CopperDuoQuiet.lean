import Rule30.CopperDuoThin

/-! On this family a phase-qualified guard decides actual queue exhaustion. -/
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

variable (n : Nat)

private theorem during (j : Nat) (l : j<4) :
    ¬guarded (current n true true (count n+j)) := by
  rw [current,state,plus]
  change ¬guarded (iterateSource CTS.next (current n true true (count n)) _)
  rw [generated,rest,plenty]
  rcases (show j=0 ∨ j=1 ∨ j=2 ∨ j=3 by omega) with rfl|rfl|rfl|rfl <;>
    simp [guarded,guard,pairs,active,iterateSource,CTS.next,Pad.target,program,second]

theorem continuing (i : Nat) : clear (current n true true i) := by
  by_cases p : i<count n
  · exact beforeMark _ _ _ _ p
  refine ⟨productive _ _,?_⟩
  by_cases q : i<turn n
  · rw [show i=count n+(i-count n) by omega]; exact during _ _ (by unfold turn at q;omega)
  by_cases r : i<reduced n
  · exact sweepClear _ _ (by omega) r
  exact reducedClear _ _ (by omega)

theorem negative {a b : Bool} (h : ¬active a b) : a=true ∧ b=true := by
  cases a <;> cases b <;> simp [active] at *

theorem outcome (a b : Bool) :
    (Halts CTS.next CTS.halted (first (input n a b)) ↔ active a b) ∧
    (Halts CTS.next guarded (first (input n a b)) ↔ active a b) := by
  by_cases h : active a b
  · exact ⟨iff_of_true (drained _ _ _ h) h,
      iff_of_true ⟨count n,(marked n a b).mpr h⟩ h⟩
  obtain ⟨rfl,rfl⟩ := negative h
  exact ⟨iff_of_false (fun ⟨i,g⟩ => (continuing n i).1 g) h,
    iff_of_false (fun ⟨i,g⟩ => (continuing n i).2 g) h⟩

end Rule30.Copper.Duo
