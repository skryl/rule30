import Rule30.CompassRingWindow
import Rule30.CenterMasks

/-!
A packed finite check for the empty Ring input. Each of 32 candidate
words gets a strip of 2,048 lanes, one per absolute site. A one in
the final bitset certifies an occurrence at some time below 512.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Ring.Cover
open Center.Masks (repeatBlock zeroes)
open Plan.Packed (ones update)
open Packet (evolve)

def source := (5 ||| (repeatBlock 143 HeadPilot.rightWord 5 <<< 7)) <<< 1800
def start := evolve source 417

def dt (temporal : Bool) (k : Nat) := if temporal then k else 0
def dx (temporal : Bool) (k : Nat) := if temporal then 0 else k

def test (temporal : Bool) (x t k : Nat) :=
  let d := dt temporal k
  let u := evolve x d >>> (703-t-d+dx temporal k)
  repeatBlock 2048 u 5 ^^^ zeroes 16 (11+k)

def check (temporal : Bool) (x t : Nat) : Nat → Nat
  | 0 => ones 65536
  | k+1 => check temporal x t k &&& test temporal x t k

def seen (temporal : Bool) (x t : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => check temporal x t 5 ||| seen temporal (update 1 x) (t+1) n

set_option maxRecDepth 25000 in
set_option maxHeartbeats 6000000 in
theorem space : seen false start 0 512=ones 65536 := by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 6000000 in
theorem time : seen true start 0 512=ones 65536 := by decide +kernel

end Rule30.Rotor.Front.Pair.Compass.Ring.Cover
