import Rule30.PentaMatchSource
import Rule30.PentaVeilWalk

/-! The autonomous startup variants have different installed phases
from the direct rows, and opposite masks at address 3. -/
namespace Rule30.Penta.Match.Boot
open Rotor.Front.Pair.Compass
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def phase (b : Bool) : Nat := if b then 24 else 10
def key (b : Bool) := Veil.mask q 2 (phase b)
def value (b : Bool) : Nat → Bool
  | 0 => !b
  | 1 => b
  | 2 => false
  | _ => b

private theorem witness (b : Bool) (i : Fin 4) (x : Nat)
    (h : Queue.Fast.Film.Checks (0x36000000000 >>> (39-dist i.val)) 42 16
      (32*(phase b+Veil.off 2 i.val)) x) (z : x.testBit 0=value b i.val) :
    key b i.val=value b i.val := by
  have a : (-39:Int)+↑(39-dist i.val : Nat)= -↑(dist i.val) := by
    have v : dist i.val≤39 := (show ∀j : Fin 4,dist j.val≤39 by decide) i
    omega
  have e := (reference (39-dist i.val)).run (32*(phase b+Veil.off 2 i.val)) 0
  rw [Int.natCast_zero,Int.add_zero,a,Queue.Fast.Film.verify h,z] at e
  rw [key,Veil.mask,taps i,←Nat.zero_add (phase b+_),←q.offset,stepSize]
  exact e

theorem masks (b : Bool) (i : Fin 4) : key b i.val=value b i.val := by
  rcases i with ⟨_|_|_|_|i,h⟩ <;> cases b
  · exact witness false 0 0x3606b (by decide +kernel) rfl
  · exact witness true 0 0x3606a (by decide +kernel) rfl
  · exact witness false 1 0xd81aca0 (by decide +kernel) rfl
  · exact witness true 1 0xd81abc5 (by decide +kernel) rfl
  · exact witness false 2 0x1b035940a6 (by decide +kernel) rfl
  · exact witness true 2 0x1b03578b32 (by decide +kernel) rfl
  · exact witness false 3 0x3606b2814de (by decide +kernel) rfl
  · exact witness true 3 0x3606af1664f (by decide +kernel) rfl
  all_goals omega

end Rule30.Penta.Match.Boot
