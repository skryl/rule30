import Rule30.ForwardLoomHarvestReport

/-! The same stationary alarms cover early second-sweep issues,
late third-sweep issues, and all-time circulation. -/
namespace Rule30.ForwardLoom.Harvest
open Seam Cycle Watched

theorem witness {w : Word} {i : Nat} (h : Harvest.report true w=some i) :
    First (Harvest.source w) (command w i) ∧
    Sent (Harvest.input w) (108+Harvest.date w.length i) ∧
    firstGap (Harvest.input w) (108+Harvest.date w.length i) ∧
    Missing (Harvest.input w) (54+clockIndex w.length i) := by
  have a := Harvest.loud h
  rw [show 108+Harvest.date w.length i=2*(54+clockIndex w.length i) by
    unfold Harvest.date clockIndex;split <;> omega]
  exact ⟨(firstIssue h).2,a.packet,a.first,a.missed⟩

theorem exact (w : Word) :
    (doubleLow (Harvest.input w) ↔ Halts CTS.next Seam.marked (Harvest.source w)) ∧
    (alarm.eventually (Harvest.input w) ↔ Halts CTS.next Seam.marked (Harvest.source w)) ∧
    (broken (Harvest.input w) ↔ Halts CTS.next Seam.marked (Harvest.source w)) := by
  cases h : Harvest.report true w with
  | none =>
    have e := Harvest.quiet h
    have no : ¬Halts CTS.next Seam.marked (Harvest.source w) := by
      rintro ⟨t,k⟩
      exact Harvest.never h t k
    have f : ¬broken (Harvest.input w) := by
      rintro ⟨t,k⟩
      exact Bool.false_ne_true (k.symm.trans (e.high _))
    simp [no,e.intact,e.silent,f]
  | some i =>
    obtain ⟨m,a,b,c⟩ := witness h
    have yes : Halts CTS.next Seam.marked (Harvest.source w) := ⟨_,m.1⟩
    have l : doubleLow (Harvest.input w) := ⟨_,b.1⟩
    have g : alarm.eventually (Harvest.input w) := ⟨_,a.1.1⟩
    have f : broken (Harvest.input w) := ⟨_,c.1⟩
    simp [yes,l,g,f]

end Rule30.ForwardLoom.Harvest
