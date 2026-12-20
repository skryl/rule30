import Rule30.BobbinLogicTailOptions
import Rule30.BobbinLogicEnergyUnit

/-! For two live data arms, the terminal must emit at least four
highs on the first sweep. The middle, the histories and both
continuations may vary freely. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Clock
open Ages.Fold (spell image root)
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 6000000

theorem zero : ∀p,accepts (spell p [])=false := by decide +kernel
theorem one : ∀p i,accepts (spell p [i])=false := by decide +kernel
theorem two : ∀p i j,accepts (spell p [i,j])=false := by decide +kernel
private theorem triple0 : ∀i j k,accepts (spell 0 [i,j,k])=false := by decide +kernel
private theorem triple1 : ∀i j k,accepts (spell 1 [i,j,k])=false := by decide +kernel
private theorem triple2 : ∀i j k,accepts (spell 2 [i,j,k])=false := by decide +kernel
private theorem triple3 : ∀i j k,accepts (spell 3 [i,j,k])=false := by decide +kernel
private theorem triple4 : ∀i j k,accepts (spell 4 [i,j,k])=false := by decide +kernel

theorem three (p : Digit) : ∀i j k,accepts (spell p [i,j,k])=false := by
  have h := (show ∀r : Digit,r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 by decide) p
  rcases h with rfl|rfl|rfl|rfl|rfl
  · exact triple0
  · exact triple1
  · exact triple2
  · exact triple3
  · exact triple4

theorem minimum {m t : Tape} (h : ∀b,Key b m t) : 4≤Energy.mass t := by
  have r := normalized h
  rw [←Energy.mass.length t 0]
  change 4≤(image t).length
  generalize root t=p at r
  generalize image t=w at r ⊢
  cases w with
  | nil => rw [zero] at r;contradiction
  | cons i w =>
    cases w with
    | nil => rw [one] at r;contradiction
    | cons j w =>
      cases w with
      | nil => rw [two] at r;contradiction
      | cons k w =>
        cases w with
        | nil => rw [three] at r;contradiction
        | cons => simp

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Clock
