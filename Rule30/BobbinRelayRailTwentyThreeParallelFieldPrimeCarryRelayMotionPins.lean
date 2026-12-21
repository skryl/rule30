import Rule30.BobbinRelayRailTwentyThreeParallelFieldPrimeCarryRelayMotionStream
import Rule30.BobbinRelayRailTwentyThreeParallelFieldPrimeCarryRelayFlagRead

/-!
Every 5,850-ray instruction has exactly one unsigned data pin at
offset 1,323. The two-tick header shift is transparent beyond the
last four rays of the closing field.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

namespace Field.Pair.Prime.SixPulse.Command.Motion
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)
open Trio.Logic.Store

theorem later (x : Tape) (i : Nat) (l : 4≤i) :
    fillTrace Switch.two x i=steps x 2 i := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le l
  rw [Nat.add_comm 4 k]
  rfl

theorem far (x : Tape) (n i : Nat) (l : 4≤i) :
    fillTrace Switch.two x (n+i)=fillTrace Switch.two (drop x n) i := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le l
  rw [Nat.add_comm 4 k,←Nat.add_assoc]
  rfl

def fixed (o : Flow.Op) := fillTrace Switch.two (record o false Switch.zero)

theorem single (o : Flow.Op) (b : Bool) (s : Tape) (i : Nat) (l : i<5850) :
    fillTrace Switch.two (record o b s) i=if i=1323 then b else fixed o i := by
  by_cases e : i<4
  · rw [if_neg (by omega),fixed,record,record,Switch.shifted,Switch.shifted]
    exact Switch.load_early _ _ _ _ (by rw [span_entry];omega)
  have r := Nat.le_of_not_gt e
  rw [later _ i r,fixed,later _ i r,Machine.Fixed.tickSame ((size o b).same s Switch.zero) _ _ l,
    record,record,congrFun (o.switch (Flag.tiles entry) b false (tape back Switch.zero)) i,
    RingScan.replace,span_entry]

theorem after (o : Flow.Op) (b : Bool) (s : Tape) :
    drop (fillTrace Switch.two (record o b s)) 5850=fillTrace Switch.two s := by
  have e : drop (record o b s) 5646=tape back s := by
    rw [show 5646=338+5308 by rfl,Rec.split,record,←span_entry,Prime.tail,(o.size b).endAt]
  have z : drop (fillTrace Switch.two (tape back s)) 204=fillTrace Switch.two s := by
    rw [Switch.shifted,←span_back,Switch.load_tail]
  funext i
  rw [drop,show 5850+i=5646+(204+i) by omega,far _ _ _ (by omega),e]
  exact congrFun z i

def shifted (f : Code) (a : Tape) (j : Nat) := fillTrace Switch.two (stream f a j)

theorem skip (f : Code) (a : Tape) (j : Nat) :
    drop (shifted f a 0) (5850*j)=shifted f a j := by
  induction j with
  | zero => funext i;simp [drop]
  | succ j ih =>
    rw [Nat.mul_succ,Rec.split,ih,shifted,advance f a j,after]
    rfl

theorem atRecord (f : Code) (a : Tape) (j i : Nat) (l : i<5850) :
    shifted f a 0 (5850*j+i)=if i=1323 then a j else fixed (f j) i := by
  change drop (shifted f a 0) (5850*j) i=_
  rw [skip,shifted,advance f a j]
  exact single _ _ _ _ l

end Field.Pair.Prime.SixPulse.Command.Motion
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
