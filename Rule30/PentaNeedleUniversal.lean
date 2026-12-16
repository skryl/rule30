import Rule30.PentaNeedleTaps
import Rule30.PentaCM
import Rule30.PentaPulse

/-! Two external endpoints for this clock. Both need the input
length and arithmetic on the counters. Neither theorem supplies a
stationary receiver for an unbounded number of commands. -/
namespace Rule30.Penta.Needle
open HiddenTile.Ivy.Fifo (Word line)
open HeadContact (Train)
set_option Elab.async false

def stops (p : CTS.Program) (A : View) (m : Nat) :=
  ∃k,(walk p A m k).extent=k

theorem exhaustion (p : CTS.Program) (e : Train) (w : Word) :
    stops p (installed e w) w.length ↔ Halts CTS.next CTS.halted (CTS.initial p w) := by
  have at_k (k : Nat) (h : ∀j<k,line p w j≠[]) :
      (walk p (installed e w) w.length k).extent=k ↔ line p w k=[] := by
    rw [dates (calibrated e w) (available e w _) h]
    simp [book]
  constructor
  · rintro ⟨k,a⟩
    by_cases h : ∀j<k,line p w j≠[]
    · exact ⟨k,(at_k k h).mp a⟩
    by_cases v : ∃j,line p w j=[]
    · exact v
    exact False.elim (h (fun j _ f => v ⟨j,f⟩))
  rintro ⟨k,f⟩
  by_cases v : stops p (installed e w) w.length
  · exact v
  have never (i : Nat) : line p w i≠[] := by
    induction i using Nat.strongRecOn with
    | ind i ih => exact fun g => v ⟨i,(at_k i ih).mpr g⟩
  exact False.elim (never k f)

variable (p : Two.CM.Table) (s : Two.CM.State)

theorem fixed : stops Fixed.source (installed One.train (CM.input p s)) (CM.input p s).length ↔
    Two.CM.Terminates p s := (exhaustion ..).trans (CM.terminates p s)

def report (A : View) (m j : Nat) :=
  head A (Pulse.tick j) (walk Pulse.source A m (Pulse.tick j))

theorem repeated (e : Train) (service : Nat → Prop) (h : ∀i,∃j,i≤j ∧ service j) (cut : Nat) :
    (∃j,cut≤j ∧ service j ∧
      report (installed e (Pulse.input p s)) (Pulse.input p s).length j=true) ↔
    Two.CM.Terminates p s := by
  rw [←Pulse.retry p s service h cut]
  refine exists_congr fun j => and_congr_right fun _ => and_congr_right fun _ => ?_
  rw [report,reads _ _ _ _ (Pulse.live p s _)]
  cases (line Pulse.source (Pulse.input p s) (Pulse.tick j)).head? with
  | none => simp
  | some b => simp

end Rule30.Penta.Needle
