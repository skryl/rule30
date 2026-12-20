import Rule30.GridRevisitVisitCommandClock
import Rule30.GridRevisitVisitDuetReread

/-!
Through tick 12i+457 the signal on x = t has only the ordinary clock
highs, with one possible deletion. At the next tick the first three
highs spaced two ticks apart are complete, for either opening.
-/
namespace Rule30.Grid.Revisit.Visit.Duet
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field Saturate
open TwentyThree.ArrayBit.Parallel.Ripple (history)
set_option maxHeartbeats 22000000
set_option maxRecDepth 13000
set_option Elab.async false
set_option exponentiation.threshold 2048

variable {x y : Tape} {n i j a r : Nat} {q : Phase4} {b : Bool}
variable {s : Tape} {u : Program}
open Logic (Six chunk)
open Command (rhythm)
variable {t : Nat}

theorem arrive (hn : 2≤n) (h : Running x n i true)
    (d : drop x n=prefixTape (plate u) s) :
    let k := i+count (which u)
    Distance x (n+696) k ∧
    Mark (steps x (12*k)) (n+696) (lead (which u)) := by
  have t : drop (steps x (12*i)) n=
      prefixTape (plate u) (fillTrace (stack i) s) := by
    rw [Repeat.before,show trace _ _ _=_ from h.pulses,d]
    exact shiftStock _ _ _
  obtain ⟨g,y⟩ := packet (route u) hn h.mark t
  have v : Distance x (n+width (plate u)) (i+count (which u)) := by
    rw [Distance,Nat.mul_add,steps_add,Nat.add_comm (12*i),Profile.join,reverse_cancel,
      show trace _ _ _=_ from g,across h.pulses t,Nat.add_comm i (count _),append_train]
  rw [(constants u).1] at v y
  dsimp only
  rw [Nat.mul_add,steps_add]
  exact ⟨v,truncate y ⟨_,rfl⟩⟩

def span (b : Bool) := if b then 2 else 14

private theorem bound (b : Bool) (j : Fin (span b+1)) : j.val<(lead b).length := by
  have q := j.isLt
  cases b <;> simp [span,lead,digits] at q ⊢ <;> omega

theorem clock (b : Bool) (h : Distance x (n+1) (i+count b))
    (m : Mark (steps x (12*(i+count b))) (n+1) (lead b)) (l : t≤12*i+458) :
    steps x t n=((rhythm t && (b || decide (t≠12*i+453))) || decide (t=12*i+458)) := by
  by_cases k : t<12*(i+count b)
  · rw [Command.cycle h k]
    cases b
    · simp [count] at k
      simp [show t≠12*i+458 by omega,show t≠12*i+453 by omega]
    simp [count] at k
    simp [show t≠12*i+458 by omega]
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt k)
  have a : r≤span b := by cases b <;> simp [span,count] at * <;> omega
  have f : ∀b : Bool,∀j : Fin (span b+1),
      ((lead b)[j.val]'(bound b j)).bit =
      ((rhythm j.val && (b || decide (j.val≠9))) || decide (j.val=span b)) :=
    by decide +kernel
  have g : r<(lead b).length := by
    cases b <;> simp [lead,digits,span] at * <;> omega
  rw [steps_add,Command.visible m.future g,f b ⟨r,by omega⟩]
  simp only [rhythm,show (12*(i+count b)+r)%12=r%12 by omega]
  cases b
  · simp [count,span,show (12*(i+37)+r=12*i+453) ↔ r=9 by omega,
      show (12*(i+37)+r=12*i+458) ↔ r=14 by omega]
  simp [count,span,show (12*(i+38)+r=12*i+458) ↔ r=2 by omega]

end Rule30.Grid.Revisit.Visit.Duet
