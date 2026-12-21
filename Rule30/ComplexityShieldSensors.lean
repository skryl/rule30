import Rule30.ComplexityShieldFrame
import Rule30.ComplexityThirtyProgram
import Rule30.ComplexityTen

/-! Both of the sparse probes end at a whole number of pulse periods.
Their prepared layouts can be followed by the same clock shield. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
namespace Field.Shield
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)
set_option Elab.async false
set_option maxRecDepth 9000
set_option maxHeartbeats 3600000

variable {x s : Tape} {n i j k : Nat} {u v : Trace}
open Pair.Trio.Logic Store Flow Machine.Fixed
variable {b : Bool}
open Pair.Prime

theorem field (w : List Pair.Prime.Tile) : Prefix (Pair.Prime.tape w) (Pair.Prime.span w) :=
  ⟨Pair.Prime.tail w,Pair.Prime.early w⟩

theorem device (v : Weight.Range.Device) : Frame v.load v.size v.duration := by
  have h := (((Frame.plain (field v.front)).delay v.before).thenDo
    (((Frame.plain (fixed v.raw.testBit v.width)).inverse v.prelude.reverse).thenDo
    ((Frame.plain (field v.back)).delay v.after)))
  rw [List.length_reverse,Nat.zero_add,Nat.zero_add,Nat.zero_add,←Nat.add_assoc,←Nat.add_assoc] at h
  exact h

theorem loop (k : Nat) : Prefix (Wave.Balance.loop k) (96*k) := by
  induction k with
  | zero => exact append []
  | succ k ih =>
    rw [Nat.mul_succ,Nat.add_comm (96*k)]
    exact (field Wave.Balance.pair).thenDo ih

theorem last : Prefix (Wave.Balance.layout 9 126) 13514 :=
  (field Wave.Balance.init).thenDo ((loop 9).thenDo
    ((field Wave.Balance.joint).thenDo ((loop 126).thenDo (field Wave.Balance.terminal))))

theorem short : Frame Weight.Range.Sparse.sensor.pack 854 (12*48) :=
  device Weight.Range.Sparse.device

theorem long : Frame Thirty.sensor.pack 45384 (12*2521) := by
  have h := field Thirty.stretch
  rw [Thirty.shape.1] at h
  have p : Frame Thirty.entrance 18824 11676 :=
    ((Frame.plain (field Thirty.stem)).delay 33).thenDo ((Frame.plain h).delay 940)
  have a := (Frame.plain (fixed Thirty.fieldBits.testBit 13046)).inverse Thirty.historyBits.reverse
  rw [List.length_reverse,Thirty.historyBits,Horizon.length_word] at a
  exact (p.thenDo a).thenDo ((Frame.plain last).delay (Wave.Balance.base 9 126))

end Field.Shield
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
