import Rule30.ForwardLoomMedianReader

/-! A fixed transfer after both possible command times. On
positives, editing the true marked head prevents all reports.
Negatives present a spurious high at the earlier epoch and the
real low later. The receiver rejects the earlier high. -/
namespace Rule30.ForwardLoom.Median
open HiddenTile
open Sieve (Bits)

def edit (d : Nat) (u v : Bits) :=
  Alder.change (code.row (raw d u v)) (time d u v true) (ray d+↑(time d u v true))

variable {d : Nat} {u v : Bits} (h : Fits d u v)

theorem sample : (plan h).sample=true := by
  have z := sense h true
  rw [row h,←atPoint h] at z
  exact ((plan h).actual).symm.trans z

theorem intervention : edit d u v=(plan h).edit := by
  rw [edit,row h,←atPoint h]
  rfl

include h

theorem result : Sieve.value u v true=choice u v := by
  have e := (Mirror.pin u v (h.1.trans h.2.symm)).trans (SparseTag.weights u v)
  apply Bool.eq_iff_iff.mpr
  rw [Sieve.value,Sieve.Gate.value,Bool.and_eq_true,Bool.not_eq_true',←Bool.not_eq_true,e,choice]
  simp

theorem transfer : run (code.row (raw d u v)) (clock d) (spot d)=true := by
  rw [row h,←atJoin h,←atSpot h]
  exact ((plan h).delivered).trans (sample h)

theorem report : Mirror.Report (run (code.row (raw d u v))) (date d) (choice u v) := by
  have z := (plan h).response
  rw [sample,atDate] at z
  rw [row h,←result h]
  exact z

theorem erased : run (code.row (raw d u v)) (time d u v true) (ray d+↑(time d u v true))=true ∧
    edit d u v (clock d) (spot d)=false ∧ Mirror.Report (edit d u v) (date d) false := by
  have z := (plan h).intervention
  have e := (plan h).transferred
  rw [atSpot,atJoin,sample] at e
  rw [sample,atDate] at z
  rw [intervention h]
  exact ⟨sense h true,e,z⟩

theorem heard : Elm.alarm (run (code.row (raw d u v))) ↔ Reaches (beginAt d u v) := by
  rw [(report h).1.1,source h,choice,decide_eq_true_eq]

theorem detected : Elm.detector.eventually (code.row (raw d u v)) ↔ Reaches (beginAt d u v) := by
  exact (report h).1.2.1.trans (by rw [source h,choice,decide_eq_true_eq])

end Rule30.ForwardLoom.Median
