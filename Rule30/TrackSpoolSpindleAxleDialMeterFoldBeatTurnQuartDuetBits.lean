import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatTurnQuartDuetClock

/-!
Read one lane from the wider return certificate.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Turn.Quart.Duet
set_option Elab.async false
set_option maxHeartbeats 160000000
set_option maxRecDepth 64000

def see (x : Box) (v i : Nat) := Plan.Packed.bit 256 v i x.lane

theorem edges : ∀p d : Bool,∀q : Fin 4,∀w : Fin 16,∀i : Fin 55,
    let s : Box := ⟨p,d,q,w⟩
    see s (trace 0) i.val=s.seed.testBit i.val ∧
    see s (trace 16) i.val=s.next.seed.testBit i.val := by decide +kernel

theorem drives (x : Box) (t i : Nat) (l : i<2) :
    see x (wide t) i=(clock (phase x.reg.script+t)).testBit i := by
  rw [(aligns x).1]
  have q := range x
  rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
  · simp only [see,wide,wide.emit256,Plan.Packed.bit,Nat.mul_zero,Nat.zero_add,
      Nat.testBit_or,Nat.testBit_shiftLeft,decide_eq_false (by omega : ¬256≤x.lane),
      Bool.false_and,Bool.or_false]
    split <;> simp [*,q]
  · simp only [see,wide,wide.emit256,Plan.Packed.bit,Nat.mul_one,
      Nat.testBit_or,Nat.testBit_shiftLeft,decide_eq_true (by omega : 256≤256+x.lane),
      Bool.true_and,Nat.add_sub_cancel_left]
    split <;> split <;> simp [*,q]

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Turn.Quart.Duet
