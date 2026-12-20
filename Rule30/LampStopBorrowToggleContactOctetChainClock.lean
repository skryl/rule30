import Rule30.LampStopBorrowToggleContactOctetChainTurn

/-!
Aligning only the eastern suffix with an endless pad train is
enough to clock arbitrary changing values in all nine positions.
The suffix remains aligned after the update, so the same law applies
at every later visit.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Guard.Octet.Wide.Chain
open Ruler (frame)
open Packet (Has)
open HiddenTile.Relay (put)
set_option Elab.async false
set_option maxHeartbeats 4200000
set_option maxRecDepth 7800

def Aligned (z w : Row) (x y : Bool) (i : Nat) :=
  ∀r,9≤r → z r=frame (Endless.board w x y) (Turn.tick 1 i) r

def change (z : Row) (r : Int) (a : Bool) :=
  if a then put z r (!z r) else z

variable {w z : Row} {x y b d : Bool} {i k : Nat} {p : Reg}

theorem Aligned.change (h : Aligned z w x y i) (r : Int) (l : r<9) (a : Bool) :
    Aligned (Chain.change z r a) w x y i := by
  intro j m
  rw [Chain.change]
  split
  · rw [put,if_neg (by omega),h j m]
  exact h j m

theorem Aligned.next (h : Aligned z w x y i) :
    Aligned (frame z 12288) w x y (i+1) := by
  intro r l
  rw [Ruler.same h _ _ l,←Ruler.add,
    show Turn.tick 1 i+12288=Turn.tick 1 (i+1) by unfold Turn.tick;omega]

theorem Aligned.update (h : Aligned z w x y i) (g : Has z 0 9 (p.bits b d)) :
    Has (frame z 12288) 0 9 ((p.next b d).bits b d) := by
  let n := 2*i+4
  let t := Turn.tick 1 i
  let f := frame (Turn.board w n false x y) t
  let r : Row := fun j=>if j<9 then z j else f j
  have c : Clocked r 201 (n-i) false :=
    (Wide.contact w n false x y (i:=i) (by unfold n;omega)).1.replace
      (fun _ l => if_neg (by omega))
  have d' : Has r (201-201) 9 (p.bits b d) := by
    intro k l
    rw [show (201:Int)-201=0 by rfl]
    change _=if (0:Int)+↑k<9 then _ else _
    rw [if_pos (by omega)]
    exact g k l
  have a := live c d' (by unfold n;omega) (k:=1) (by unfold n;omega)
  rw [decide_eq_false (by unfold n;omega : 1≠n-i),
    show Stride.output b false false=b by cases b<;>rfl,
    show 12288*1=12288 by rfl,show (201:Int)-201=0 by rfl,go,go] at a
  intro k l
  rw [a k l,frame,frame]
  apply light_cone
  intro j _ u
  change (if j<9 then z j else f j)=_
  split
  · rfl
  next m =>
    rw [h j (by omega),show f j=frame (Turn.board w n false x y) t j by rfl,frame,frame]
    symm
    exact Endless.imitate _ _ _ _ _ _ (by
      unfold n Turn.tick Endless.edge Turn.pads;omega)

theorem Aligned.future (h : Aligned z w x y i) (g : Has z 0 9 (p.bits b d)) (k : Nat) :
    Aligned (frame z (12288*k)) w x y (i+k) ∧
    Has (frame z (12288*k)) 0 9 ((go b d p k).bits b d) := by
  induction k with
  | zero => rw [Nat.mul_zero,Ruler.origin,Nat.add_zero,go];exact ⟨h,g⟩
  | succ k ih =>
    rw [Nat.mul_succ,Ruler.add,go]
    exact ⟨ih.1.next,ih.1.update ih.2⟩

theorem actualSignals (w : Row) (x y : Bool) (i : Nat) :
    let f := frame (Endless.board w x y) (Turn.tick 1 i)
    Aligned f w x y i ∧ Has f 0 9 ((state x y i).bits (!x) (x || y)) := by
  refine ⟨fun _ _=>rfl,?_⟩
  intro k l
  rw [frame,show (0:Int)+↑k+↑(Turn.tick 1 i)=first i+↑k by
    unfold first Turn.siteAt Turn.tick;omega]
  exact trajectory w x y i k l

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Guard.Octet.Wide.Chain
