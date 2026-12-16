import Rule30.ForwardLoomCycleWrite

/-! The two controls have a common length and command site.
For any number of earlier writes and later pending groups the
same single-cell edit suppresses or creates the report. -/
namespace Rule30.ForwardLoom.Cycle
open Seam

def testTime (k : Nat) := 54*(k+2)+18
def trial (k : Nat) (w : Word) := edit (run (input w) (testTime k))

theorem allOrdinary (l : Nat) : first true (List.replicate l true)=none := by
  induction l with
  | zero => rfl
  | succ l ih => rw [List.replicate_succ,first];simp [hit,turn,ih]

theorem veto (k l : Nat) :
    let w := positive k l
    let Y := trial k w
    firstGap (input w) (testTime k+4) ∧
    output (run Y 4)=loop ∧ Cycle.Safe Y := by
  let v := true::List.replicate l true
  have g := contact (v:=v) (rank_low k) rfl
  have a : first true v=none := by simp [v,first,hit,turn,allOrdinary]
  have d : latchAt (lead k++[false])=testTime k := by
    simp [latchAt,Cycle.position,testTime,lead]
  have e : (lead k++[false])++v=positive k l := by simp [positive,trials,v]
  have m := g.2.2.1.2.1
  have n := g.2.2.2.2
  change Answer _ 2 (first true v) at n
  rw [a,Answer,rerun,d,e] at n
  rw [rerun,d,e] at m
  exact ⟨(markedAt (active k l)).2.2.2,m,n⟩

theorem awaken (k l : Nat) :
    let w := full k l
    let Y := trial k w
    ¬doubleLow (input w) ∧
    output (run Y 4)=[true,true] ∧ Strike Y 2 := by
  let v := true::List.replicate l true
  have g := contact (v:=v) (entered (k+1)) rfl
  have d : latchAt (lead (k+1))=testTime k := by
    simp [latchAt,Cycle.position,testTime,lead]
  have e : lead (k+1)++v=full k l := by rw [extending];simp [full,trials,v]
  have m := g.2.2.1.2.1
  have n := g.2.2.2.2
  rw [rerun,d,e] at m n
  exact ⟨(never (miss k l true)).2.2.2,m,n⟩

end Rule30.ForwardLoom.Cycle
