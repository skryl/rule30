import Rule30.ForwardLoomRejoinSeries

namespace Rule30.ForwardLoom.Rejoin
open Seam

theorem seriesAlarm (d n : Nat) :
    let w := series d n
    firstGap (input true w) (1778+40*d) ∧
    (∀j,beat (input false w) j=true) ∧
    ¬doubleLow (edited true w) ∧
    firstGap (edited false w) (310+40*d) := by
  have e : verdict true (series d n)=some (2*d) := named _ _ _
  have g : verdict false (series d n)=none := named _ _ _
  have t : sendAt (2*d)=1778+40*d := by unfold sendAt date shift;omega
  have u : 290+date (2*d)=310+40*d := by unfold date shift;omega
  rw [←t,←u]
  exact ⟨(positive e).1,whole g,swapNo (b:=true) g,(swapYes (b:=false) e).1⟩

theorem seriesWrites (d n j : Nat) (l : j<n) :
    let w := series d n
    let v := List.replicate (n-j-1) true
    let t := tagTime false (series d j) (true::v) j
    let s := source false w
    let X := run (input false w) (1778+40*d+20*j)
    returned X=loop ∧ returned X=issued (after s (t+1)) ∧
      after s (t+4)=entry true v (j+1) := by
  have h := (many d j).writes rfl (List.replicate (n-j-1) true)
  have c : series d j++true::List.replicate (n-j-1) true=series d n := by
    rw [series,series,List.append_assoc,←List.replicate_succ]
    have k (a b : Nat) : List.replicate a true++List.replicate b true=
        List.replicate (a+b) true := by
      induction a with
      | zero => simp
      | succ a ih => rw [List.replicate_succ,List.cons_append,ih,Nat.succ_add,List.replicate_succ]
    rw [k,show j+(n-j-1+1)=n by omega]
  have z : time (series d j)+20=1778+40*d+20*j := by
    simp [time,series,zeros];omega
  dsimp only at h
  rw [c,z] at h
  exact h

end Rule30.ForwardLoom.Rejoin
