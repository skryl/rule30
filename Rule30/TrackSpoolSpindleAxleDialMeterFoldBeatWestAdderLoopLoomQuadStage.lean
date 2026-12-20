import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatWestAdderLoopLoomQuadAlt

/-! A common physical interface for both routes through the temporary register. -/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.West.Adder.Joint.Loop.Loom.Quad
open Carrier (ray)
open Commands (Op)
set_option maxRecDepth 7600
set_option maxHeartbeats 2950000

def lane (w : List Op) (p : Stream) := lower 3 (cat w p)
def pulse (d : Bool) (p : Stream) := lane (launch d) (lane (land d) p)
def Starts (w : List Op) := ∀p:Stream,
  let z := cat w p
  z 0=(true,true) ∧ D z 0=zero ∧ D (D z) 0=zero

variable {x : Row} {t : Nat} {j : Int} {p : Stream} {r : Reg} {d l : Bool} {w : List Op}

theorem openLane (a : Starts w) (g : Sends x t j (lane w p))
    (h : read8 x t j=low l) :
    Feed x t (j+6) w ∧ Sends x (t+w.length) (j+6) p := by
  let z := cat w p
  obtain ⟨u,v,n⟩ := a p
  have f : port x t (j+2)=D (D z) 0 := by
    rw [n,port,show j+2-1=j+1 by omega]
    exact Prod.ext (congrArg (fun q:State=>q.1.1) h)
      (congrArg (fun q:State=>q.1.2.1) h)
  have k : port x t (j+2+2)=D z 0 := by
    rw [v,show j+2+2=j+4 by omega,nextPair]
    exact congrArg (fun q:State=>pair q.1) h
  have b : port x t (j+2+2+2)=z 0 := by
    rw [show z 0=(true,true) from u,port,show j+2+2+2-1=j+4+1 by omega,show j+2+2+2=j+4+2 by omega]
    exact Prod.ext (congrArg (fun q:State=>q.2.1) h)
      (congrArg (fun q:State=>q.2.2.1) h)
  have s : Sends x t j (D (D (D z))) := g
  rw [show j+6=j+2+2+2 by omega]
  exact (((s.move f).move k).move b).take

theorem atSix (x : Row) (t : Nat) (j : Int) :
    sample x t (j+6)=remaining (sample x t j) (ray x t (j+17)) (ray x t (j+18))
      (ray x t (j+19)) (ray x t (j+20)) (ray x t (j+21)) (ray x t (j+22)) := by
  simp only [sample,read8,read4,remaining,Int.add_assoc]
  rfl

theorem Slot.intermediate (g : Slot x t j (pulse d p) r) :
    let u := t+(launch d).length
    Sends x u (j+6) (lane (land d) p) ∧ sample x u (j+6)=middle d r := by
  have a : Starts (launch d) := by intro q;cases d <;> exact ⟨rfl,rfl,rfl⟩
  have k : read8 x t j=low r.lo := congrArg Prod.fst g.data
  obtain ⟨b,h⟩ := openLane (p:=lane (land d) p) a g.stream k
  have z := sweep b
  rw [g.panel] at z
  exact ⟨h,z.trans (first _ _ _ _ _ _ _ _ _)⟩

theorem Slot.alternate (g : Slot x t j (pulse d p) r) :
    Slot x (t+28) (j+12) p (result d r) := by
  obtain ⟨b,h⟩ := g.intermediate
  have a : Starts (land d) := by intro q;cases d <;> exact ⟨rfl,rfl,rfl⟩
  have k : read8 x (t+(launch d).length) (j+6)=low (interim d r).lo := congrArg Prod.fst h
  obtain ⟨e,f⟩ := openLane a b k
  have z := sweep e
  rw [atSix x (t+(launch d).length) (j+6),h] at z
  rw [←duration d,←Nat.add_assoc,show j+12=j+6+6 by omega]
  exact ⟨f,z.trans (second _ _ _ _ _ _ _ _ _)⟩

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.West.Adder.Joint.Loop.Loom.Quad
