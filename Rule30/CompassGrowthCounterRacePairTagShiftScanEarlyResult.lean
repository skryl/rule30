import Rule30.CompassGrowthCounterRacePairTagShiftScanEarlyRead

/-!
At the last command the pending bit was generated three commands
earlier. The natural run reports on the very next raw row. On a
separate copy, admitting a single new one in front of that bit
continues forever. The same two scans read both ordinary queues
on both sides of the pop. The earlier trajectory is unchanged.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
namespace Shift
namespace Scan
namespace Early

def last (n : Nat) := 4*block n-1

theorem provenance (n : Nat) :
    let j := 8*block n-4
    let c := source (finite n)
    c j=cfg 0 [true,false] ∧ emitted (c j)=[true,false] ∧
    c (j+1)=cfg 1 [false,true,false] ∧ c (j+2)=cfg 2 [true,false] ∧
    c (j+3)=cfg 3 [false] ∧ c (j+4)=cfg 0 [] := by
  let j := 8*block n-4
  have b : source (finite n) j=cfg 0 [true,false] := by
    rw [show j=4*(2*block n-1) by unfold j;unfold block;omega]
    change after (cfg 0 (full (2*block n))) _=_
    rw [remain (by omega),show 2*block n-(2*block n-1)=1 by unfold block;omega]
    rfl
  change source (finite n) j=_ ∧ emitted (source (finite n) j)=_ ∧
    source (finite n) (j+1)=_ ∧ source (finite n) (j+2)=_ ∧
    source (finite n) (j+3)=_ ∧ source (finite n) (j+4)=_
  rw [source] at b
  rw [source,b,plus _ j 1,plus _ j 2,plus _ j 3,plus _ j 4,b]
  exact ⟨rfl,rfl,rfl,rfl,rfl,by simp [after,iterateSource,CTS.next,cfg,program];decide⟩

theorem last_zero (n : Nat) :
    source (finite n) (2*last n+1)=cfg 3 [false] ∧ inserted n (last n)=cfg 3 [true,false] := by
  have a : source (finite n) (2*last n+1)=cfg 3 [false] := by
    rw [show 2*last n+1=8*block n-4+3 by unfold last block;omega]
    exact (provenance n).2.2.2.2.1
  refine ⟨a,?_⟩
  rw [(one_more (show last n<4*block n by unfold last block;omega)).2.1,a]
  rfl

theorem last_scan (n : Nat) :
    let t := elapsed (8*block n-1)
    let u := run (board.row (finite n)) t
    let v := admit u
    Gives (incoming u) [false] ∧ Gives (incoming v) [true,false] ∧
    Gives (outgoing (step u)) [] ∧ Gives (outgoing (step v)) [false,true,false] ∧
    (∀r,countAt (step u) r=countAt (step v) r) := by
  have b := outputs (n:=n) (i:=last n) (by unfold last block;omega)
  dsimp only at b ⊢
  rw [(last_zero n).1,(last_zero n).2] at b
  rw [show 8*block n-1=2*last n+1 by unfold last block;omega,opening_row]
  exact b

theorem last_choice (n : Nat) :
    let t := elapsed (8*block n-1)
    let u := run (board.row (finite n)) t
    let v := admit u
    First (run (board.row (finite n))) (t+1) ∧
    monitor.Rel (cfg 3 [false]) u ∧ monitor.Rel (cfg 3 [true,false]) v ∧
    alarm.fires (step u) ∧ ¬alarm.fires (step (Growth.replace u 10 false)) ∧
    (∀j,¬alarm.fires (run v j)) ∧
    (∀j,pulse (repairAt n (last n) j)=order j ∧ ¬alarm.fires (repairAt n (last n) j)) ∧
    (∀j<t,repairAt n (last n) j=run (board.row (finite n)) j) ∧
    (∀j,repairAt n (last n) (t+j)=run v j) := by
  have g : last n<4*block n := by unfold last block;omega
  have a := (realization (Nat.le_refl n)).2.2.1
  have h := Here.frame _ _ _ (2*last n+1) (terminating n)
  rw [(before_report (by omega : 2*last n+1<8*block n)).1,opening_row] at h
  change Here (source (finite n) _) _ at h
  rw [(last_zero n).1] at h
  have b := (suffix g).init
  rw [(last_zero n).2] at b
  dsimp only at a ⊢
  rw [show 8*block n-1=2*last n+1 by unfold last block;omega] at a ⊢
  have p := a.1
  rw [run,opening_row] at p
  rw [opening_row]
  refine ⟨a,h,b,p,(veto g).2.2.2,no_alarm g,repaired g,?_,?_⟩
  · intro j l
    rw [repairAt,Guard.splice,if_pos l]
  intro j
  rw [repairAt,Guard.splice,if_neg (by omega),Nat.add_sub_cancel_left]

end Early

end Scan

end Shift

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
