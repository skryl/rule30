import Rule30.ForwardLoomPostingSensor

/-! The measured bit is the generated selector on every input
for which selection matters. Every other pair gives a nonzero
displacement for both physical pin values. -/
namespace Rule30.SparseTag.Posting
open Offset (width pair fields raw length central representative chosen center source)
open ForwardLoom.Escort (Gate adjust_score)
open Offset (distinguish)
open ForwardLoom.Balance (Station)
open ForwardLoom.Scale (detector)
open ForwardLoom.Offset (word verdict)
open Rotor.Front.Pair.Compass.Queue.Flare

variable (d m n : Nat) (b : Bool)

theorem receives (h : chosen m n) :
    (station d m n).sample (entry d m n b)=b := by
  change (basis d (central (m+n))).row (entry d m n b+age d (central (m+n)))
    ((basis d (central (m+n))).tap (Select.address (d+1) (central (m+n))+1))=b
  rw [center m n h]
  exact phase ..

theorem programEq :
    (station d m n).work=ForwardLoom.Escort.adjust (station d m n).sense (word (pair m n)) := by
  dsimp only [station,plan,gate,Gate.sense,bias]

theorem pulse :
    ((station d m n).answer (entry d m n b)==(station d m n).sense)=
      (station d m n).sample (entry d m n b) := by
  rw [Gate.answer]
  cases (station d m n).sense <;> cases (station d m n).sample (entry d m n b) <;> decide

theorem reverse :
    ((!(station d m n).answer (entry d m n b))==(station d m n).sense)=
      (!(station d m n).sample (entry d m n b)) := by
  rw [Gate.answer]
  cases (station d m n).sense <;> cases (station d m n).sample (entry d m n b) <;> decide

theorem result : detector.eventually (start d m n b) ↔ m+b.toNat≠n+1 := by
  rw [start,Station.heard,programEq,adjust_score,pulse]
  change ForwardLoom.Weave.score (word (pair m n)) _≠2*width (m+n) ↔ _
  rw [verdict]
  by_cases a : chosen m n
  · rw [receives d m n b a]
  exact iff_of_true (fun h => a (distinguish m n _ h)) (fun h => a (distinguish m n _ h))

theorem intervention : detector.eventually (edit d m n b) ↔ m+(!b).toNat≠n+1 := by
  rw [edit,Station.reversed,programEq,adjust_score,reverse]
  change ForwardLoom.Weave.score (word (pair m n)) _≠2*width (m+n) ↔ _
  rw [verdict]
  by_cases a : chosen m n
  · rw [receives d m n b a]
  exact iff_of_true (fun h => a (distinguish m n _ h)) (fun h => a (distinguish m n _ h))

theorem detects :
    detector.eventually (code.row (raw (d+1) m n b)) ↔ Reaches (CTS.initial program (raw (d+1) m n b)) := by
  rw [encoded,result,Offset.source]

theorem swapped :
    detector.eventually (edit d m n b) ↔ Reaches (CTS.initial program (raw (d+1) m n (!b))) := by
  rw [intervention,Offset.source]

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

end Rule30.SparseTag.Posting
