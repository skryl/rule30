import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatWestAdderLoopLoomQuad

/-! Every command, both incoming bits and all 64 unknown eastern continuations. -/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.West.Adder.Joint.Loop.Loom.Quad
set_option maxRecDepth 7300
set_option maxHeartbeats 4600000
set_option synthInstance.maxSize 1024
set_option Elab.async false

theorem resetLow : Valid (set false) := by intro l;cases l <;> decide +kernel
theorem resetHigh : Valid (set true) := by intro l;cases l <;> decide +kernel
theorem clearLow : Valid (clear false) := by intro l;cases l <;> decide +kernel
theorem clearHigh : Valid (clear true) := by intro l;cases l <;> decide +kernel
theorem checkZero : Valid zeroTest := by intro l;cases l <;> decide +kernel
theorem checkBorrow : Valid borrow := by intro l;cases l <;> decide +kernel
theorem checkInv : Valid ⟨true,true,false⟩ := by intro l;cases l <;> decide +kernel

theorem valid (a : Cmd) : Valid a := by
  obtain ⟨u,v,w⟩ := a
  cases u <;> cases v <;> cases w
  · exact resetLow
  · exact clearLow
  · exact resetHigh
  · exact clearHigh
  · exact checkZero
  · exact checkBorrow
  · exact checkInv
  · exact checkDec

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.West.Adder.Joint.Loop.Loom.Quad
