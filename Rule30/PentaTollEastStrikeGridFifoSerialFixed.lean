import Rule30.PentaTollEastStrikeGridFifoSerialTag
import Rule30.DoubleRelayBobbinTrackFixed

/-! A single finite-state sweep for the existing universal eight-rule
source. The width counts the streaming register. The constant outputs,
including the large program word, are part of the transition table. -/
namespace Rule30.Penta.Toll.East.StrikeGrid.Fifo.Serial.Tag
open DoubleRelay.Bobbin.Track.Fixed (source input)
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 740

theorem size (p : CTS.Program) (i n : Nat) : (table p i n).memory.width=2*n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    change 2+(table p (i+1) n).memory.width=_
    rw [ih]
    omega

theorem width (p : CTS.Program) : (compile p).memory.width=13+2*p.size := by
  change 12+(table p 0 p.size).memory.width+1=_
  rw [size]
  omega

def interpreter := compile source

theorem registers : interpreter.memory.width=29 := width source

variable {m : Nat} (p : Fin m → Two.Instr (Fin m)) (s : Two.Config (Fin m))

def encode := mark (input p s)

theorem universal : Halts interpreter.step halted (encode p s) ↔
    Halts (Two.step p) (Two.stopped p) s :=
  (correct source (input p s)).symm.trans (DoubleRelay.Bobbin.Track.Fixed.correct p s)

end Rule30.Penta.Toll.East.StrikeGrid.Fifo.Serial.Tag
