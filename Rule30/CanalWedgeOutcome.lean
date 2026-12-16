import Rule30.CanalWedgePass

namespace Rule30.Coupler.Wedge.Drain
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock)
open Ruler (frame)
open DoubleTape (Returns)
open Copper
open Copper.Pad (program)
open Copper.Loop (pairs token sizePairs Setup)
open Pulse (Word)
open Queue.Binary (age body elapsed)
open Queue.Flare.Focus.Path (live state plus successor)
set_option maxRecDepth 6000
set_option Elab.async false

/-! Every label except 1111 drains. The dark input enters a
two-step productive cycle. This is a source classification only. -/
variable (n : Nat) (l : Label)

theorem only (h : shine l≠true) : l=dark := by
  obtain ⟨a,b,c,d⟩ := l
  cases a <;> cases b <;> cases c <;> cases d <;> first | rfl | exact (h rfl).elim

set_option maxHeartbeats 1500000 in
theorem drains (h : shine l=true) : CTS.halted (iterateSource CTS.next (base l) 32) := by
  obtain ⟨a,b,c,d⟩ := l
  cases a <;> cases b <;> cases c <;> cases d <;>
    first | rfl | contradiction

theorem cycle : base dark=Pad.first (pairs 2) ∧
    iterateSource CTS.next (base dark) 2=base dark := ⟨rfl,rfl⟩

theorem ongoing (i : Nat) : ¬CTS.halted (iterateSource CTS.next (base dark) i) := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases h : i<2
    · rcases show i=0 ∨ i=1 by omega with rfl|rfl <;> unfold CTS.halted <;> decide +kernel
    rw [show i=2+(i-2) by omega,plus,cycle.2]
    exact ih (i-2) (by omega)

theorem forever (i : Nat) : ¬CTS.halted (current n dark i) := by
  intro h
  have u := ongoing i
  rw [←reduced n dark] at u
  apply u
  rw [current,state,←plus,Nat.add_comm,plus]
  change CTS.halted (Siren.after (current n dark i) _)
  rw [Siren.freeze h]
  exact h

theorem iffShine : Halts CTS.next CTS.halted (Pad.first (tape n l)) ↔ shine l=true := by
  constructor
  · rintro ⟨i,h⟩
    by_cases e : shine l=true
    · exact e
    rw [only l e] at h
    exact (forever n i h).elim
  · intro h
    refine ⟨endTurn n l+32,?_⟩
    rw [plus]
    change CTS.halted (iterateSource CTS.next (current n l _) 32)
    rw [reduced]
    exact drains l h

end Rule30.Coupler.Wedge.Drain
