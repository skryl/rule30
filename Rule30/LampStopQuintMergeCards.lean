import Rule30.LampStopQuintMerge
import Rule30.LampStopQuintRun

/-!
The erasing triple has the same duration and displacement as the
permutation triples. States 1 and 3 leave distinct intermediate
physical words whose boundary actions coincide on the last card.
-/
namespace Rule30.LampStop.Quint.Merge
open Borrow.Toggle (Word)
set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 100000000

def first : Op → State → Word
  | .perm a => Quint.first a
  | .erase => pick ⟨0x1c3d,0x3333b⟩ ⟨0x023d,0xec33b⟩ ⟨0x283d,0xfe33b⟩ ⟨0x173d,0xfb33b⟩ ⟨0x323d,0xb833b⟩

def second : Op → State → Word
  | .perm a => Quint.second a
  | .erase => pick ⟨0x1472,0xbbb8e⟩ ⟨0x3672,0xe3b8e⟩ ⟨0x1072,0xefb8e⟩ ⟨0x0e72,0xe3b8e⟩ ⟨0x3a72,0x33b8e⟩

theorem first_valid (a : Op) (s : State) : Good (first a s) := by
  cases a with
  | perm a => exact Quint.first_valid a s
  | erase =>
    have z : ∀i : State, Verify.verify (first .erase i)=true := by decide +kernel
    exact Verify.valid (z s)

theorem second_valid (a : Op) (s : State) : Good (second a s) := by
  cases a with
  | perm a => exact Quint.second_valid a s
  | erase =>
    have z : ∀i : State, Verify.verify (second .erase i)=true := by decide +kernel
    exact Verify.valid (z s)

theorem first_link (a : Op) (s : State) :
    Link (initial 0) (initial s) (first a 0) (first a s) := by
  cases a with
  | perm a => exact Quint.first_link a s
  | erase => apply Bridge.link;revert s;decide +kernel

theorem second_link (a : Op) (s : State) :
    Link (first a 0) (first a s) (second a 0) (second a s) := by
  cases a with
  | perm a => exact Quint.second_link a s
  | erase => apply Bridge.link;revert s;decide +kernel

theorem third_link (a : Op) (s : State) :
    Link (second a 0) (second a s) (initial (a.apply 0)) (initial (a.apply s)) := by
  cases a with
  | perm a => exact Quint.third_link a s
  | erase => apply Bridge.link;revert s;decide +kernel

end Rule30.LampStop.Quint.Merge
