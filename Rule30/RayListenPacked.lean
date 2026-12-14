import Rule30.RayListenMasks
import Rule30.TransitInstructionPacked
import Rule30.TransitSync

/-!
Check four initial states times fifteen pairs of masked exchanges on
all 32 diagonal classes of the edge. Each visit has the shortest
delay compatible with its mask. The only missing pair will be
excluded for arbitrary rows, times and delays.
-/
namespace Rule30.Listen

def lag (a b : Bool) : Nat := if b then 1 else if a then 2 else 0

def Legal (a b c d : Bool) : Prop :=
  (a,b)≠(true,false) ∨ (c,d)≠(true,false)

instance (a b c d : Bool) : Decidable (Legal a b c d) := by
  unfold Legal;infer_instance

namespace Packed
open Transit.Instruction.Packed (rows select fold)
open Transit.Sync (wall width)
open Plan.Packed (ones)

def boundary (w t : Nat) (b : Bool) := select (rows w t >>> 2) b

def high (w t : Nat) : Nat → Nat
  | 0 => ones width
  | k+1 => high w t k &&& boundary w (t+k) true

def gate (w t : Nat) (a b : Bool) :=
  boundary w t false &&& select (rows w t >>> 3) a &&&
    high w (t+1) (lag a b) &&& boundary w (t+1+lag a b) false

def window (w : Nat) (s u a b c d : Bool) :=
  ones (width-15) &&& select w s &&& select (w >>> 1) (s ^^ u) &&&
    gate w 0 a b &&& gate w (1+lag a b) c d

def classes (test : Nat → Nat) : Nat → Nat
  | 0 => 0
  | t+1 => classes test t ||| (test (wall t) <<< (32-2*t))

def seen (s u a b c d : Bool) :=
  fold (classes (fun w => window w s u a b c d) 16) 8

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
theorem checked : ∀ s u a b c d : Bool,
    Legal a b c d → seen s u a b c d = ones 32 := by decide +kernel

end Packed
end Rule30.Listen
