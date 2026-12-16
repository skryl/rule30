import Rule30.QueueVetoRewritePast

/-! A single-site contact veto exchanges the complete rows
exactly. The edited copy is quiet at all subsequent ticks. -/
namespace Rule30.QueueVeto.Rewrite
open Rotor.Front.Pair.Compass
open Queue.Tower.Sentry.Canal
open Queue.Fast (Clock Top)
open Ruler (frame)
open DoubleTape (Returns)
open Pulse (Word)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age elapsed body)
open Generated (Match detector tested captured stamp veto)

variable (n : Nat) (b : Bool)

def report := date n+72

theorem ringing : detector.fires (run (start n false) (report n)) ∧
    ∀ t<report n, ¬detector.fires (run (start n false) t) := by
  obtain ⟨a,s⟩ := (panel n false).fire (polarity n false)
  constructor
  · rw [report,run_add,restored]
    exact tested.mpr (captured s)
  intro t l m
  have z := tested.mp m
  by_cases h : t≤date n
  · exact before n false t h z
  have r := z.now
  unfold report at l
  rw [show t=date n+(t-date n) by omega,run_add,restored] at r
  exact (a.1 _ (by omega)).2 r

theorem forever (t : Nat) : ¬detector.fires (run (start n true) t) := by
  intro m
  have z := tested.mp m
  by_cases h : t≤date n
  · exact before n true t h z
  have r := z.now
  rw [show t=date n+(t-date n) by omega,run_add,restored] at r
  exact ((panel n true).block (polarity n true)).1 0 _ r

theorem response : detector.eventually (start n b) ↔ b=false := by
  cases b
  · exact iff_of_true ⟨_,(ringing n).1⟩ rfl
  exact iff_of_false (fun ⟨t,h⟩ => forever n t h) (by decide)

theorem exchange :
    veto (run (start n false) (date n))=run (start n true) (date n) := by
  rw [restored,restored]
  funext i
  rw [veto]
  split
  · subst i
    exact (polarity _ _).symm
  exact samePlate _ _ (by assumption)

theorem vetoed (u : Nat) :
    ¬detector.fires (run (veto (run (start n false) (date n))) u) := by
  rw [exchange,←run_add]
  exact forever _ _

theorem separate : Rightmost (start n false) (start n true) (ray n) := by
  have e : ∀ i≥ray n+1, frame (start n false) (date n) i=frame (start n true) (date n) i := by
    intro i h
    rw [frame,frame,restored,restored,samePlate _ _ (by unfold ray at h;omega)]
  have t := Edge.previous (finite n false) (finite n true) e
  constructor
  · intro m
    have j : ∀ i≥ray n, start n false i=start n true i := by
      intro i h
      by_cases a : i=ray n
      · rw [a,m]
      exact t _ (by omega)
    have u := Ruler.same j (date n) _ (Int.le_refl _)
    rw [frame,frame,ray,Int.sub_add_cancel,restored,restored,polarity,polarity] at u
    contradiction
  exact fun i l => t _ (by omega)

end Rule30.QueueVeto.Rewrite
