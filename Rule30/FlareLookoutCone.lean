import Rule30.FlareLookoutSwitch
import Rule30.WatchRayHead

namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Lookout
open Center.Reverse (word short crop)
open Center (word_bit)
set_option Elab.async false

open Watched.Control.Motion.Vault.Ray (walk)

/-- Test the center and slide an overlapping 22-bit window. -/
def returns (u : Nat) := (walk u 11).testBit 0 == u.testBit 11
def continues : Nat → Nat → Bool
  | 0, _ => true
  | k+1, u =>
    let v := u+2^22
    (returns u && continues k (u/2)) ||
      (returns v && continues k (v/2))

def start (s i : Nat) := 0x621+2048*(s+16*i)
def excluded (i : Nat) :=
  !(continues 39 (start 6 i) || continues 39 (start 10 i) || continues 39 (start 14 i))

/-- Split the expensive branches into small, independently checked
kernel reductions. No search result is accepted as an assumption. -/
theorem prune {k u : Nat}
    (a : (returns u && continues k (u/2))=false)
    (b : (returns (u+2^22) && continues k ((u+2^22)/2))=false) :
    continues (k+1) u=false := by rw [continues,a,b];rfl

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Lookout
