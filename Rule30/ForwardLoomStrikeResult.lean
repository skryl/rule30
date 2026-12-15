import Rule30.ForwardLoomStrikeSensor

/-! The measured bit is high at the actual marked head tap
on each sensitive positive. Every other pair gives a nonzero
displacement for both physical pin values. -/
namespace Rule30.SparseTag.Strike
open Offset (raw chosen width pair distinguish source)
open ForwardLoom.Escort (Gate)
open ForwardLoom.Balance (Station)
open ForwardLoom.Scale (detector)
open ForwardLoom.Offset (word verdict)
open Rotor.Front.Pair.Compass.Queue.Flare

variable (d m n : Nat) (b : Bool)

theorem literal : (station d m n).sense=true := sense d (m+n)

theorem contact (h : chosen m n) :
    (station d m n).sample (entry d m n b)=(b==beta (m+n)) := by
  change (basis d (m+n)).row (entry d m n b+age d (m+n))
    ((basis d (m+n)).tap (address d (m+n)+1))=_
  have t := phase d (m+n) b
  rw [Offset.center m n h] at t
  exact t

def sample := ((station d m n).sample (entry d m n b)==beta (m+n))

theorem receives (h : chosen m n) : sample d m n b=b := by
  rw [sample,contact d m n b h]
  cases beta (m+n) <;> cases b <;> rfl

theorem answer :
    ((station d m n).answer (entry d m n b)==beta (m+n))=sample d m n b ∧
    ((!(station d m n).answer (entry d m n b))==beta (m+n))=(!sample d m n b) := by
  rw [Gate.answer,literal,sample]
  cases (station d m n).sample (entry d m n b) <;> cases beta (m+n) <;> decide

theorem programEq : (station d m n).work=
    ForwardLoom.Escort.adjust (beta (m+n)) (word (pair m n)) := rfl

theorem result : detector.eventually (start d m n b) ↔ m+b.toNat≠n+1 := by
  rw [start,Station.heard,programEq,ForwardLoom.Escort.adjust_score,(answer d m n b).1]
  change ForwardLoom.Weave.score (word (pair m n)) _≠2*width (m+n) ↔ _
  rw [verdict]
  by_cases a : chosen m n
  · rw [receives d m n b a]
  exact iff_of_true (fun h => a (distinguish m n _ h)) (fun h => a (distinguish m n _ h))

theorem intervention : detector.eventually (edit d m n b) ↔ m+(!b).toNat≠n+1 := by
  rw [edit,Station.reversed,programEq,ForwardLoom.Escort.adjust_score,(answer d m n b).2]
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

end Rule30.SparseTag.Strike
