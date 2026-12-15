import Rule30.ForwardLoomDepthSensor

/-! The moving Queue launch controls the tie. Every other pair
reports for either bit at that location. -/
namespace Rule30.SparseTag.Depth
open ForwardLoom.Escort (Gate)
open ForwardLoom.Balance (Station record)
open ForwardLoom.Scale (detector)
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Queue (launch)
open Duel (terms)

variable (m n : Nat) (b : Bool)

theorem picked :
    (station m m).sample (entry m m false)=(!sense m) ∧
    (station m m).sample (entry m m true)=sense m := by
  have f (d : Bool) :
      (station m m).sample (entry m m d)=
        (basis m).row (entry m m d+age m) ((basis m).tap (address m+1)) := by
    change (basis (middle m m)).row (entry m m d+age (middle m m))
      ((basis (middle m m)).tap (address (middle m m)+1))=_
    rw [center]
  rw [f,f]
  exact phase m

theorem receives : (station m m).answer (entry m m b)=b := by
  have a : entry m m true+(station m m).age=launch (station m m).address (payload m true) := by
    change entry m m true+age (middle m m)=launch (address (middle m m)) _
    rw [center]
    exact arrival m
  have h := ((station m m).letter (entry m m true) a).mpr rfl
  rw [Gate.answer,(picked m).2,beq_iff_eq] at h
  rw [Gate.answer,←h]
  cases b
  · rw [(picked m).1];simp
  rw [(picked m).2];simp

theorem result : detector.eventually (start m n b) ↔ m≠n ∨ b=true := by
  rw [start,Station.heard]
  change ForwardLoom.Weave.score (record (terms m n)) _≠2*(size m n/14) ↔ _
  rw [←dimensions,ForwardLoom.Balance.verdict,Duel.value]
  by_cases e : m=n
  · subst n
    rw [receives]
    simp
  exact iff_of_true (.inl (by omega)) (.inl e)

theorem intervention : detector.eventually (edit m n b) ↔ m≠n ∨ b=false := by
  rw [edit,Station.reversed]
  change ForwardLoom.Weave.score (record (terms m n)) _≠2*(size m n/14) ↔ _
  rw [←dimensions,ForwardLoom.Balance.verdict,Duel.value]
  by_cases e : m=n
  · subst n
    rw [receives]
    simp
  exact iff_of_true (.inl (by omega)) (.inl e)

theorem detects :
    detector.eventually (code.row (raw m n b)) ↔ Reaches (CTS.initial program (raw m n b)) := by
  rw [encoded,result,source]

theorem nonregular : ¬Rotor.Front.Pair.Compass.Ring.Peak.Color.regular
    (fun w => detector.eventually (code.row w)) := regularity detects

theorem observer :
    let c := clock m n b
    detector.eventually c.x ↔ ∃ k,c.RawReport
      (Rotor.Front.Pair.Compass.Queue.Fast.shape program) 3 k 0 := by
  dsimp only
  rw [(contact m n b).1,←encoded,detects]
  exact (clock m n b).rawObserver (p:=target) (loaded m n b) rfl

end Rule30.SparseTag.Depth
