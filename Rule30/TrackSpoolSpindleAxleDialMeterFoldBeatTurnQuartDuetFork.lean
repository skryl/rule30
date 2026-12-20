import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatTurnQuartDuetTrailReturn

/-!
A real split at a generated western sign. The same site feeds
two opposite directions. The western output supplies the sign
for the next branch, the eastern one selects a hold or a toggle.
The two alternatives use the same locations, dates and target value.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Turn.Quart.Duet.Fork
open Ruler (frame)
open BlockCut (leftIter)
set_option maxRecDepth 5600
set_option maxHeartbeats 3200000

def code (b m : Bool) := 0x213+256*b.toNat+(if m then 1024 else 2048)
structure At (x : Row) (a : Int) (b m : Bool) : Prop where
  edge : Center.Edge x a
  data : BlockCut.Has x a 0 (code b m) 12

def Output (x : Row) (q : Int) (b : Bool) :=
  x q=b ∧
  Rule30.run x 1 (q-1)=b ∧ Rule30.run x 2 (q-2)=(!b) ∧
  Rule30.run x 1 q=true ∧ Rule30.run x 1 (q+1)=(!b) ∧
  Rule30.run x 1 (q+2)=false ∧ Rule30.run x 2 (q+1)=b ∧
  Trail.Used x q (!b)

variable {x : Row} {a : Int} {b m : Bool}

theorem launch (b : Bool) : At (Rule30.run (Trail.row b) 14) (-12) (!b) (!b) := by
  refine ⟨(Trail.edge b).after 14,?_⟩
  have e := (Trail.launch b).later (Trail.edge b) 14
  have g : ∀d,∀i:Fin 12,(leftIter (Trail.word d) 14).testBit i.val=
      (code (!d) (!d)).testBit i.val := by decide +kernel
  intro i l
  change Rule30.run (Trail.row b) 14 ((2:Int)-↑(0+14:Nat)+↑i)=_
  exact (e i (by omega)).trans (g b ⟨i,l⟩)

theorem At.next (h : At x a b m) :
    At (Rule30.run x 2) (a-2) (!b) (!b) := by
  have g : ∀d z,∀i:Fin 12,(leftIter (code d z) 2).testBit i.val=
      (code (!d) (!d)).testBit i.val := by decide +kernel
  refine ⟨h.edge.after 2,?_⟩
  intro i l
  have q := ((h.data.later h.edge 2) i l).trans (g b m ⟨i,l⟩)
  simpa only [BlockCut.along,Rule30.run,Int.natCast_zero,Int.sub_zero,Nat.zero_add] using q

theorem At.issued (h : At x a b m) : Trail.Issued x (a+8) (!b) := by
  have v : ∀d e,(code d e).testBit 8=d ∧ (code d e).testBit 9=true ∧
      ((code d e).testBit 10 || (code d e).testBit 11)=true := by decide +kernel
  have d (i : Nat) (l : i<12) : x (a+↑i)=(code b m).testBit i := by
    simpa only [BlockCut.along,Rule30.run,Int.natCast_zero,Int.sub_zero] using h.data i l
  rw [Trail.Issued,Bool.not_not,show a+8+1=a+↑(9:Nat) by omega,
    show a+8+2=a+↑(10:Nat) by omega,show a+8+3=a+↑(11:Nat) by omega,
    show a+8=a+↑(8:Nat) by omega,d _ (by decide),d _ (by decide),d _ (by decide),d _ (by decide)]
  exact v b m

theorem At.output (h : At x a b m) : Output x (a+8) b := by
  have h1 : ∀d z,
      let y := leftIter (code d z) 1
      y.testBit 8=d ∧ y.testBit 9=true ∧ y.testBit 10=(!d) ∧ y.testBit 11=false ∧
      (leftIter (code d z) 2).testBit 8=(!d) ∧
      (leftIter (code d z) 2).testBit 11=d := by decide +kernel
  obtain ⟨u,v,w,q,r,s⟩ := h1 b m
  have p (i t : Nat) (l : i<12) :
      Rule30.run x t (a-↑t+↑i)=(leftIter (code b m) t).testBit i := by
    simpa only [BlockCut.along,Nat.zero_add] using (h.data.later h.edge t) i l
  refine ⟨h.issued.1.trans (Bool.not_not b),?_,?_,?_,?_,?_,?_,Trail.consume h.issued⟩
  · rw [show a+8-1=a-↑(1:Nat)+↑(8:Nat) by omega,p 8 _ (by decide),u]
  · rw [show a+8-2=a-↑(2:Nat)+↑(8:Nat) by omega,p 8 _ (by decide),r]
  · rw [show a+8=a-↑(1:Nat)+↑(9:Nat) by omega,p 9 _ (by decide),v]
  · rw [show a+8+1=a-↑(1:Nat)+↑(10:Nat) by omega,p 10 _ (by decide),w]
  · rw [show a+8+2=a-↑(1:Nat)+↑(11:Nat) by omega,p 11 _ (by decide),q]
  · rw [show a+8+1=a-↑(2:Nat)+↑(11:Nat) by omega,p 11 _ (by decide),s]

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Turn.Quart.Duet.Fork
