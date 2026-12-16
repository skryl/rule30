import Rule30.DoubleRelayBobbinTrackPulseSlotEdit
import Rule30.DoubleRelayBobbinTrackPulseGapPins

/-! The entire computation for each pair fits in the ninety cells
forced by the preceding reset. The edit column belongs to this cone. -/
namespace Rule30.DoubleRelay.Bobbin.Track.PulseGap.Slot
open Packet Rule30.Plan.Packed
set_option Elab.async false

def advance (q : Pair) (i v : Nat) := update 1 (join 1 1 (signal q i).toNat v)
def put (o : Option Bool) (v : Nat) :=
  match o with
  | none => v
  | some c => Carrier.put v c

def coil (q : Pair) (o : Option Bool) : Nat → Nat
  | 0 => seed
  | i+1 => put (if i=40 then o else none) (advance q i (coil q o i))

variable {w : Stock} {n m v i : Nat} {x : Row} {q : Pair}

theorem patched (h : Has x 1 n v) (o : Option Bool) :
    Has (set o x) 1 n (put o v) := by
  cases o with
  | none => exact h
  | some c => exact Carrier.written h c

theorem tick (g : Has x 1 n v) (e : x 0=signal q i) :
    Has (step x) 1 (n-1) (advance q i v) := by
  by_cases a : n=0
  · intro k l
    omega
  have z : Has x 0 1 (signal q i).toNat := by
    intro k l
    rw [show k=0 by omega,Int.natCast_zero,Int.zero_add,e]
    cases signal q i <;> rfl
  exact (z.append g).after 1 (by omega)

variable (g : (plan w).Installed x) (f : Edits) (a : w n=some q)
include g a

theorem known (i : Nat) (l : i≤89) :
    Has (trace w x f (start n+i)) 1 (90-i) (coil q (f n) i) := by
  induction i with
  | zero => exact freshAt g f n
  | succ i ih =>
    have z := ((follows w x f).actual g (start n+i)).center.trans (clock a (by omega))
    rw [←Nat.add_assoc,trace,inside a _ (by omega),coil,show 90-(i+1)=90-i-1 by omega]
    exact patched (tick (ih (by omega)) z) _

theorem pin :
    (advance q 40 (coil q (f n) 40)).testBit 2=
      step (trace w x f (start n+40)) 3 := by
  have z := ((follows w x f).actual g (start n+40)).center.trans (clock a (by decide))
  exact tick (known g f a 40 (by decide)) z 2 (by decide)

end Rule30.DoubleRelay.Bobbin.Track.PulseGap.Slot
