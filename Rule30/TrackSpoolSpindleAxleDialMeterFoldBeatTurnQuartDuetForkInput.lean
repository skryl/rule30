import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatTurnQuartDuetForkRun

/-!
Nine sites without an eastern constraint. The complementary raw
input bit at offset eight is enough to determine every branch.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Turn.Quart.Duet.Fork
open BlockCut (leftIter)
set_option maxRecDepth 5000
set_option maxHeartbeats 2500000

def Front (x : Row) (a : Int) (v : Bool) :=
  Center.Edge x a ∧ BlockCut.Has x a 0 (0x13+256*(!v).toNat) 9

variable {x : Row} {a : Int} {v : Bool}

theorem Front.low (h : Front x a v) (i : Nat) (l : i<9) :
    x (a+↑i)=(0x13+256*(!v).toNat).testBit i := by
  simpa only [BlockCut.along,Rule30.run,Int.natCast_zero,Int.sub_zero] using h.2 i l

theorem Front.pin (h : Front x a v) : x (a+8)=(!v) := by
  have g : ∀b:Bool,(0x13+256*(!b).toNat).testBit 8=(!b) := by decide +kernel
  exact (h.low 8 (by decide)).trans (g _)

def wide (v p q r : Bool) :=
  0x13+256*(!v).toNat+512*p.toNat+1024*q.toNat+2048*r.toNat

theorem Front.wider (h : Front x a v) :
    BlockCut.Has x a 0 (wide v (x (a+9)) (x (a+10)) (x (a+11))) 12 := by
  have g : ∀d p q r,
      let w := wide d p q r
      (∀i:Fin 9,w.testBit i.val=(0x13+256*(!d).toNat).testBit i.val) ∧
      w.testBit 9=p ∧ w.testBit 10=q ∧ w.testBit 11=r := by decide +kernel
  obtain ⟨u,p,q,r⟩ := g v (x (a+9)) (x (a+10)) (x (a+11))
  intro i l
  simp only [BlockCut.along,Rule30.run,Int.natCast_zero,Int.sub_zero]
  by_cases e : i<9
  · exact (h.low i e).trans (u ⟨i,e⟩).symm
  rcases (by omega : i=9 ∨ i=10 ∨ i=11) with rfl|rfl|rfl
  · exact p.symm
  · exact q.symm
  exact r.symm

theorem fromRaw (h : Front x a v) :
    At (Rule30.run x 6) (a-6) v v := by
  have g : ∀d p q r,∀i:Fin 12,(leftIter (wide d p q r) 6).testBit i.val=
      (code d d).testBit i.val := by decide +kernel
  refine ⟨h.1.after 6,?_⟩
  intro i l
  have e := ((h.wider.later h.1 6) i l).trans (g v _ _ _ ⟨i,l⟩)
  simpa only [BlockCut.along,Nat.zero_add,Rule30.run,Int.natCast_zero,Int.sub_zero] using e

theorem Front.stream (h : Front x a v) (k : Nat) :
    Output (Rule30.run x (6+2*k)) (a+2-2*↑k) (rotate v k) := by
  have e := (fromRaw h).future k
  rwa [←run_add,show a-6+8=a+2 by omega] at e

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Turn.Quart.Duet.Fork
