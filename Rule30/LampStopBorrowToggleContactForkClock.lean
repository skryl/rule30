import Rule30.LampStopBorrowToggleContactForkPast
import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatTurnQuartDuetForkInput

/-!
Every bit choice and every flight duration share the same
clock near the stationary receiver. Four nonzero pairs suffice.
The sign itself remains live through the final tick.
-/
namespace Rule30.LampStop.Borrow.Toggle.Contact.Fork
open HiddenTile (Strip)
open HiddenTile.Restart (ladder under realized Past)
set_option Elab.async false
set_option maxHeartbeats 7500000
set_option maxRecDepth 12000

open Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Turn.Quart

def rim (k : Nat) : Int := ↑(Duet.Fork.date k)-1

variable {x : Row} {v : Bool} {a : Int} {k : Nat}

private theorem start (h : Duet.Fork.Front x a v) (n : Nat) :
    BlockCut.Has x a (2+2*n) 0x13 8 := by
  induction n with
  | zero =>
    have q : ∀b : Bool,∀i : Fin 8,
        (BlockCut.leftIter (0x13+256*(!b).toNat) 2).testBit i.val=(0x13:Nat).testBit i.val :=
      by decide +kernel
    intro i l
    exact ((h.2.later h.1 2) i (by omega)).trans (q v ⟨i,l⟩)
  | succ n ih =>
    have q : ∀i : Fin 8,(BlockCut.leftIter 0x13 2).testBit i.val=(0x13:Nat).testBit i.val :=
      by decide +kernel
    rw [show 2+2*(n+1)=2+2*n+2 by omega]
    intro i l
    exact ((ih.later h.1 2) i l).trans (q ⟨i,l⟩)

private theorem pressure : ∀r : Fin 5,0<r.val → ∀i : Fin 2,
    (BlockCut.leftIter 0x13 (4-r.val)).testBit (8-2*r.val+i.val)=(pair r.val).testBit i.val :=
  by decide +kernel

theorem common (e : Center.Edge x (rim k))
    (h : Duet.Fork.Front (run x 8) (rim k-8) v) : Driven x (Duet.Fork.date k) := by
  intro r l b i u
  by_cases z : 4<r
  · have d : pair r=0 := by rw [show r=r-5+5 by omega];rfl
    rw [d,(e.after _).2 _ (by unfold rim;omega),Nat.zero_testBit]
  have g := ((start h k).later h.1 (4-r)) (8-2*r+i) (by omega)
  rw [BlockCut.along,←run_add,show 8+(2+2*k+(4-r))=Duet.Fork.date k-r by
    unfold Duet.Fork.date;omega,
    show rim k-8-↑(2+2*k+(4-r):Nat)+↑(8-2*r+i:Nat)=7-↑r+↑i by
      unfold rim Duet.Fork.date;omega] at g
  exact g.trans (pressure ⟨r,by omega⟩ l ⟨i,u⟩)

theorem delivered (h : Duet.Fork.Front (run x 8) (rim k-8) v) :
    run x (Duet.Fork.date k) 7=Duet.Fork.rotate v k := by
  have g := (h.stream k).1
  rw [←run_add,show 8+(6+2*k)=Duet.Fork.date k by unfold Duet.Fork.date;omega,
      show rim k-8+2-2*↑k=7 by unfold rim Duet.Fork.date;omega] at g
  exact g

end Rule30.LampStop.Borrow.Toggle.Contact.Fork
