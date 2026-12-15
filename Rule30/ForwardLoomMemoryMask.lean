import Rule30.ForwardLoomMemory

/-! Thirty terminal ticks of the incoming wave. These narrower masks
force the actual write into the register before its decisive test. -/
namespace Rule30.ForwardLoom.Memory
open Rotor.Front.Pair.Compass.Queue.Flare
open Center (word_bit)
open Center.Reverse (word short)

def focus : Nat → Nat
  | 0 => 0x54555455
  | 1 => 0xc9c948c9
  | 2 => 0x6860486
  | 3 => 0x45454544
  | 4 => 0x41414040
  | 5 => 0x6042404
  | 6 => 0x10101100
  | 7 => 0x20802080
  | 8 => 0x20202
  | 9 => 0x44044004
  | 10 => 0x40404040
  | 11 => 0x4040404
  | 12 => 0x40404000
  | 13 => 0x40004
  | 14 => 0x20002000
  | 15 => 0x200020
  | 16 => 0x1000100
  | 17 => 0x10001000
  | 18 => 0x8000
  | 19 => 0x20002
  | 20 => 0x100010
  | 21 => 0x40404000
  | 22 => 0x80
  | 23 => 0x1000100
  | 24 => 0x2000000
  | 25 => 0x8000
  | 26 => 0x1
  | 27 => 0x10001
  | 28 => 0x20002
  | 29 => 0x4040004
  | 30 => 0x40404000
  | _ => 0

set_option maxHeartbeats 2000000 in
theorem accepted : ∀ t : Fin 30,
    Valid (phase t.val) (decide (t.val%2=1)) 5 (focus t.val) (focus (t.val+1)) :=
  by decide +kernel

end Rule30.ForwardLoom.Memory
