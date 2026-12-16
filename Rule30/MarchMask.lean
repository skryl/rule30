import Rule30.MarchTapResult

namespace Rule30.MovingReel.March.Mask
open Drive (Command)
open Cache (keep)
open Echo (Segment Has Runs West route field Agree)
open Duo (live)
open Center.Reverse (word)
open ForwardLoom.Braid (view view_run)
set_option maxRecDepth 10000
set_option maxHeartbeats 5600000
set_option Elab.async false

variable {p q z : Row} {a b c d v : Bool} {n i : Nat}
open Toggle (pad model sense result head cmd cargo payload orders sameHead strip operating)

/-! Two possible polarities. One independent bit is installed
for all four inputs, leaving the active data to supply the other operand. -/
def select (v : Bool) : Command := if v then ⟨0x20421c0,0x1b9,0x1f39c3f⟩ else Fifo.first
def stage (v : Bool) := [keep,keep,select v]
def relay (v a b : Bool) := Toggle.relay a b ^^^ (if v then 0x124 else 0)
def record (v a b : Bool) : Segment := ⟨33,relay v a b⟩

def log (v a b : Bool) : List (Nat × Segment) :=
  match a,b with
  | false,false => [
    (0x2786201,⟨28,0xaaf98f7⟩),
    (0x2209901,⟨34,0x2d74f98f7⟩),
    (0xcc987f,record v a b)]
  | false,true => [
    (0x243c10c,⟨28,0x74f98f7⟩),
    (0x278621f,⟨28,0xaaf98f7⟩),
    (0x2a09901,record v a b)]
  | true,false => [
    (0x600308,⟨32,0x641598f7⟩),
    (0x3800003,⟨40,0x83c6f7d8f7⟩),
    (0xdf2fff,record v a b)]
  | true,true => [
    (0x30f006f,⟨25,0xf7d8f7⟩),
    (0x600309,⟨32,0x641598f7⟩),
    (0x411f1f,record v a b)]

theorem arrange (v a b : Bool) : Runs (stage v) (live a b) (record v a b) := by
  apply Echo.sound (ws:=log v a b)
  cases v <;> cases a <;> cases b <;> decide +kernel

end Rule30.MovingReel.March.Mask
