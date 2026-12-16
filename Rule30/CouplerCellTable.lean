import Rule30.CouplerCell

/-! A two-bit test and a lower bound on the firing time. -/
namespace Rule30.Coupler.Wicket.Cell
open Rotor.Front.Pair.Compass.Queue.Flare
open QueueVeto.FuseTrack.History (Spot Edge)
open QueueVeto.FuseLine (First live pulse)
open Center.Reverse (word short crop)
open Center (word_bit)
set_option maxRecDepth 8192
set_option maxHeartbeats 420000
set_option Elab.async false
open TrackFront (Reports mark absent)

set_option exponentiation.threshold 1200000

variable {x : Row} {a i : Int} {k t : Nat}

open Center.Masks (full full_bit zeroes zeroes_bit)

def one := full 18 ^^^ zeroes 18 3

def slot (u v : Bool) := 0x279aa+1024*u.toNat+32768*v.toNat

set_option maxHeartbeats 15000000 in
theorem lead : ∀j : Fin 4,
    (block 10 0x1aa &&& prev 2 one (11*j.val))=block 10 0x1aa := by decide +kernel

set_option maxHeartbeats 15000000 in
theorem feed : ∀v : Bool,
    Maps 22 18 (slot false v) 11 (if v then 0x5aa else 0x1aa) := by decide +kernel

set_option maxHeartbeats 15000000 in
theorem release : ∀u v : Bool,
    Maps 33 18 (slot u v) 10 (if u && !v then 0x2fe else 0x08a) := by decide +kernel

end Rule30.Coupler.Wicket.Cell
