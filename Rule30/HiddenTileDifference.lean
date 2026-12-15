import Rule30.HiddenTileTraversal

/-!
A direct test for a count different from a specified threshold.
The old data packets stay intact. At the end of the path, a fixed
extension places the pulse fourteen sites west of the origin in
the tied case. This time the idle clock would itself report. An
on-time pulse will suppress that report and close the detector.
-/
namespace Rule30.HiddenTile.Difference
open Ruler (frame)
open Pace Pace.Piece
open Balance (part payload launch blanks image)

def bend := List.replicate 7 short++[long,long]
def lead (k : Nat) (w : List Bool) := part w (17*k)++bend
def pathTo (k : Nat) (w : List Bool) := lead k w++blanks 10
def stop (k n : Nat) := 1258+7140*n+1326*k
def gate (k n : Nat) : Int := -14-↑(stop k n)
def mark : Nat := 362
def detector : Detector where
  start := -11
  pattern := List.ofFn fun i : Fin 9 => mark.testBit i.val
  nonempty := by simp

def Calibrated (x : Row) (k : Nat) (w : List Bool) :=
  Installed x (launch k w.length) (pathTo k w)

variable {k t : Nat} {w : List Bool} {x : Row}

theorem leadSize (k : Nat) (w : List Bool) :
    width (lead k w)=8280*w.length+1326*k+582 ∧
    ticks (lead k w)=7140*w.length+170*w.count true+1156*k+510 ∧ offset (lead k w)%17=0 := by
  have s := Balance.shape w (17*k)
  rw [lead,width_append,ticks_append,offset_append,show width bend=582 by decide,
    show ticks bend=510 by decide,show offset bend=51 by decide]
  omega

theorem size (k : Nat) (w : List Bool) :
    width (pathTo k w)=8280*w.length+1326*k+1362 ∧
    ticks (pathTo k w)=7140*w.length+170*w.count true+1156*k+1190 ∧
    offset (pathTo k w)%17=0 := by
  have s := leadSize k w
  rw [pathTo,width_append,ticks_append,offset_append,(Balance.plain 10).1,
    (Balance.plain 10).2.1,(Balance.plain 10).2.2]
  omega

theorem place (k : Nat) (w : List Bool) :
    launch k w.length-↑(width (pathTo k w))=gate k w.length := by
  rw [(size _ _).1];unfold gate stop launch Balance.port Balance.time;omega

theorem fires (x : Row) (t : Nat) :
    detector.fires (run x t) ↔ Strip (frame x t) (-11-↑t) 9 mark := by
  simp only [Detector.fires,detector,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn]
  constructor
  · intro h i hi
    rw [frame,show (-11:Int)-↑t+↑i+↑t= -11+↑i by omega]
    exact h ⟨i,by simp;omega⟩
  intro h i
  have l : i.val<9 := i.isLt
  have g := h i.val l
  rw [frame,show (-11:Int)-↑t+↑i.val+↑t= -11+↑i.val by omega] at g
  exact g

theorem earlyHit (e : Calibrated x k w) (h : w.count true<k) :
    detector.fires (run x (Balance.arrival w)) := by
  let m := 17*(w.count true+1)
  have seq : pathTo k w=part w m++(blanks (17*k-m)++(bend++blanks 10)) := by
    unfold pathTo lead part blanks
    simp only [List.append_assoc]
    rw [←List.append_assoc (List.replicate m middle),Balance.concat,
      show m+(17*k-m)=17*k by unfold m;omega]
  rw [Calibrated,seq] at e
  have z := e.travel.word
  have l := Balance.shape w m
  rw [l.1,l.2.1,show 68+(7140*w.length+170*w.count true+68*m)=Balance.arrival w by
    unfold m Balance.arrival;omega,
    show launch k w.length-↑(8280*w.length+78*m)= -12-↑(Balance.arrival w) by
      unfold m Balance.arrival launch Balance.port Balance.time;omega] at z
  rw [fires]
  intro i hi
  have bit : ∀ i : Fin 9, Pace.mark.testBit (i.val+1)=mark.testBit i.val := by decide +kernel
  rw [show (-11:Int)-↑(Balance.arrival w)+↑i= -12-↑(Balance.arrival w)+↑(i+1) by omega,
    z _ (by omega)]
  exact bit ⟨i,hi⟩

end Rule30.HiddenTile.Difference
