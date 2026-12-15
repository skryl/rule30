import Rule30.ForwardLoomOffsetSensor

/-! The measured bit is the generated selector on every input
for which selection matters. Every other pair gives a nonzero
displacement for both physical pin values. -/
namespace Rule30.SparseTag.Offset
open ForwardLoom.Escort (Gate)
open ForwardLoom.Balance (Station)
open ForwardLoom.Scale (detector)
open ForwardLoom.Offset (word verdict)
open Rotor.Front.Pair.Compass.Queue.Flare

variable (d m n : Nat) (b : Bool)

theorem receives (h : chosen m n) :
    (station d m n).answer (entry d m n b)=b := by
  change (Select.gate d (central (m+n))).answer (entry d m n b)=b
  rw [center m n h]
  exact Select.receives ..

theorem result : detector.eventually (start d m n b) ↔ m+b.toNat≠n+1 := by
  rw [start,Station.heard]
  change ForwardLoom.Weave.score (word (pair m n)) _≠2*width (m+n) ↔ _
  rw [verdict]
  by_cases a : chosen m n
  · rw [receives d m n b a]
  exact iff_of_true (fun h => a (distinguish m n _ h)) (fun h => a (distinguish m n _ h))

theorem intervention : detector.eventually (edit d m n b) ↔ m+(!b).toNat≠n+1 := by
  rw [edit,Station.reversed]
  change ForwardLoom.Weave.score (word (pair m n)) _≠2*width (m+n) ↔ _
  rw [verdict]
  by_cases a : chosen m n
  · rw [receives d m n b a]
  exact iff_of_true (fun h => a (distinguish m n _ h)) (fun h => a (distinguish m n _ h))

theorem detects :
    detector.eventually (code.row (raw d m n b)) ↔ Reaches (CTS.initial program (raw d m n b)) := by
  rw [encoded,result,source]

theorem swapped :
    detector.eventually (edit d m n b) ↔ Reaches (CTS.initial program (raw d m n (!b))) := by
  rw [intervention,source]

theorem observer :
    let c := clock d m n b
    detector.eventually c.x ↔ ∃ k,c.RawReport
      (Rotor.Front.Pair.Compass.Queue.Fast.shape program) 3 k 0 := by
  dsimp only
  rw [(actual d m n b).1,←encoded,detects]
  exact (clock d m n b).rawObserver (p:=target) (loaded d m n b) rfl

theorem either :
    (detector.eventually (start d m n b) ↔ ¬detector.eventually (edit d m n b)) ↔
      chosen m n := by
  rw [result,intervention]
  unfold chosen
  cases b <;> simp <;> omega

end Rule30.SparseTag.Offset
