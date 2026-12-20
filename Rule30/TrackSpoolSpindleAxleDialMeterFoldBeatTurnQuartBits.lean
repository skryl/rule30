import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatTurnQuartClock

/-!
Read off one of the 128 parallel lanes. The boundary word
depends only on the phase of the four-bit script.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Turn.Quart
set_option Elab.async false
set_option maxHeartbeats 135000000
set_option maxRecDepth 54000

def see (s : Reg) (v i : Nat) := Plan.Packed.bit 128 v i s.lane

theorem edges : ∀p : Script,∀l d a : Bool,∀i : Fin 51,
    let s : Reg := ⟨p,l,d,a⟩
    see s (trace 0) i.val=s.seed.testBit i.val ∧
    see s (trace 16) i.val=s.next.seed.testBit i.val := by decide +kernel

theorem wires : ∀p : Script,∀l d a : Bool,∀t : Fin 96,∀i : Fin 2,
    see ⟨p,l,d,a⟩ (wire t.val) i.val=(clock (phase p+t.val)).testBit i.val := by decide +kernel

theorem drives (s : Reg) (t i : Nat) (l : i<2) :
    see s (wire t) i=(clock (phase s.script+t)).testBit i := by
  have h := wires s.script s.lo s.dir s.hi ⟨t%96,by omega⟩ ⟨i,l⟩
  dsimp only at h
  simpa only [wire,clock,show (6+t%96)%96=(6+t)%96 by omega,
      show (54+t%96)%96=(54+t)%96 by omega,show (90+t%96)%96=(90+t)%96 by omega,
      show (phase s.script+t%96)%96=(phase s.script+t)%96 by omega] using h

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Turn.Quart
