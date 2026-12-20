import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatTurnQuartDuetLaw

/-!
An arbitrary west continuation, seven independently writable
literal cells and a common eastern clock. Every eight polls the
entire moving encoding is again ready for another operation.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Turn.Quart.Duet
open Packet (Has)
open Ruler (frame)
set_option maxHeartbeats 2500000
set_option maxRecDepth 7400

def board (w : Row) (x : Data) : Row := fun i=>
  if i<2 then w i else if i<6 then x.box.west.val.testBit (i-2).toNat
  else Quart.board x.box.reg i
def Fits (z : Row) (x : Data) := Agree z (board (fun _=>false) x) 2
def State (z : Row) (x : Box) :=
  Quart.Fits z x.reg ∧ Has z 2 55 x.seed
def duration (k : Nat) := 98304*k

variable {z w : Row} {x : Data} {u : Box}

theorem installed (w : Row) (x : Data) : Fits (board w x) x := by
  intro i l
  simp only [board,if_neg (show ¬i<2 by omega)]

theorem Fits.state (h : Fits z x) : State z x.box := by
  have q : Quart.Fits z x.box.reg := by
    intro i l;rw [h i (by omega),board,if_neg (by omega),if_neg (by omega)]
  have r : Has z 2 4 x.box.west.val := by
    intro i l;rw [h _ (by omega),board,if_neg (by omega),if_pos (by omega),
      show ((2:Int)+↑i-2).toNat=i by omega]
  refine ⟨q,r.append (m:=51) (b:=x.box.reg.seed) ?_⟩
  intro i l
  rw [q _ (by omega)]
  exact (Quart.init _).2 i l

theorem State.ready (h : State z x.box) : Fits z x := by
  have r := (Has.split (n:=4) (m:=51) (a:=x.box.west.val) (b:=x.box.reg.seed) h.2).1
  intro i l
  rw [board,if_neg (by omega)]
  split
  · have g := r (i-2).toNat (by omega)
    rw [show (2:Int)+↑(i-2).toNat=i by omega] at g
    exact g.symm
  exact h.1 i (by omega)

theorem State.step (h : State z u) : State (frame z 12288) u.next := by
  have a : Clocked z u.reg.script := by
    intro t i l
    rw [Agree.front h.1 _ _ (by omega)]
    exact (Quart.init _).1 _ _ l
  have g := Duet.step a h.2
  refine ⟨?_,g.2⟩
  rw [(aligns u).2]
  exact Quart.Fits.after h.1 1

theorem State.after (h : State z u) (k : Nat) :
    State (frame z (12288*k)) (march u k) := by
  induction k with
  | zero => rw [Nat.mul_zero,Ruler.origin,march];exact h
  | succ k ih => rw [Nat.mul_succ,Ruler.add,march];exact ih.step

theorem Fits.after (h : Fits z x) (k : Nat) :
    Fits (frame z (duration k)) (exec x k) := by
  have a := h.state.after (8*k)
  rw [sequence,show 12288*(8*k)=duration k by unfold duration;omega] at a
  exact a.ready

theorem returns (w : Row) (x : Data) (k : Nat) :
    Fits (frame (board w x) (duration k)) (exec x k) := (installed w x).after k

theorem controller (w : Row) (x : Data) (k : Nat) :
    Quart.Fits (frame (board w x) (time k)) (Quart.exec x.box.reg k) :=
  Quart.Fits.after (installed w x).state.1 k

theorem tails (w : Row) (x : Data) :
    (∀i,i<2 → board w x i=w i) ∧ ∀i,201≤i → board w x i=fixed i := by
  refine ⟨fun _ h=>if_pos h,?_⟩
  intro i l
  rw [board,if_neg (by omega),if_neg (by omega)]
  exact (exteriors _).2.1 _ l

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Turn.Quart.Duet
