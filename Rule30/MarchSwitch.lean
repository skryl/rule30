import Rule30.MovingReelMarchDuoFinite

namespace Rule30.MovingReel.March.Switch
open Drive (Command)
open Cache (keep)
open Echo (Segment Has Runs West route field Agree)
open Duo (hidden live stored window)
open Center.Reverse (word)
open ForwardLoom.Braid (view view_run)
set_option maxRecDepth 10000
set_option maxHeartbeats 5600000
set_option Elab.async false

variable {p q z : Row} {a b c d : Bool} {n i : Nat}

/-! The high bit of the recovered instruction selects a demultiplexer.
Holding the payload and every other command cell fixed, setting this
one cell either clears both lanes or routes a single one according to a. -/

def select (d : Bool) : Command := ⟨0x2bdcbc2,0x5df+4096*d.toNat,0x400039⟩
def orders (d : Bool) := select d :: List.replicate 5 keep
def payload (a b : Bool) : Segment := ⟨12,window a b / 1024⟩
def send (a d : Bool) := live (a && !d) (!a && !d)

def log (a b d : Bool) : List (Nat × Segment) :=
  match a,b,d with
  | false,false,false => [
    (0x202b802,⟨18,0x17a28⟩),
    (0xc041d3,⟨22,0x2f98f7⟩),
    (0x6061e0,⟨27,0x74f98f7⟩),
    (0x278620f,⟨28,0xaaf98f7⟩),
    (0x2209901,⟨34,0x2d74f98f7⟩),
    (0x13fffff,⟨24,0xaf98f7⟩)]
  | false,false,true => [
    (0x2687201,⟨16,0xbd78⟩),
    (0x271c007,⟨19,0x578f7⟩),
    (0x34c120,⟨25,0x1ef98f7⟩),
    (0x243c10b,⟨28,0x74f98f7⟩),
    (0x278621f,⟨28,0xaaf98f7⟩),
    (0xb1e3ff,⟨24,0x4f98f7⟩)]
  | false,true,false => [
    (0x2403007,⟨18,0x17a28⟩),
    (0xc041d3,⟨22,0x2f98f7⟩),
    (0x6061e0,⟨27,0x74f98f7⟩),
    (0x278620f,⟨28,0xaaf98f7⟩),
    (0x2209901,⟨34,0x2d74f98f7⟩),
    (0x13fffff,⟨24,0xaf98f7⟩)]
  | false,true,true => [
    (0x2681921,⟨16,0xbd78⟩),
    (0x271c007,⟨19,0x578f7⟩),
    (0x34c120,⟨25,0x1ef98f7⟩),
    (0x243c10b,⟨28,0x74f98f7⟩),
    (0x278621f,⟨28,0xaaf98f7⟩),
    (0xb1e3ff,⟨24,0x4f98f7⟩)]
  | true,false,false => [
    (0x30c3807,⟨15,0x5228⟩),
    (0x309c007,⟨19,0x278f7⟩),
    (0x220e205,⟨24,0xbd98f7⟩),
    (0x2080c92,⟨30,0x16f7d8f7⟩),
    (0x24021cf,⟨33,0x641598f7⟩),
    (0x23dffff,⟨24,0xf7d8f7⟩)]
  | true,false,true => [
    (0x268020f,⟨16,0xbd78⟩),
    (0x271c007,⟨19,0x578f7⟩),
    (0x34c120,⟨25,0x1ef98f7⟩),
    (0x243c10b,⟨28,0x74f98f7⟩),
    (0x278621f,⟨28,0xaaf98f7⟩),
    (0xb1e3ff,⟨24,0x4f98f7⟩)]
  | true,true,false => [
    (0x3010e3,⟨17,0x3628⟩),
    (0x309c01f,⟨19,0x278f7⟩),
    (0x220e205,⟨24,0xbd98f7⟩),
    (0x2080c92,⟨30,0x16f7d8f7⟩),
    (0x24021cf,⟨33,0x641598f7⟩),
    (0x23dffff,⟨24,0xf7d8f7⟩)]
  | true,true,true => [
    (0xc0381f,⟨15,0x3d78⟩),
    (0x2770003,⟨19,0x578f7⟩),
    (0x34c120,⟨25,0x1ef98f7⟩),
    (0x243c10b,⟨28,0x74f98f7⟩),
    (0x278621f,⟨28,0xaaf98f7⟩),
    (0xb1e3ff,⟨24,0x4f98f7⟩)]

theorem dispatch (a b d : Bool) : Runs (orders d) (payload a b) (send a d) := by
  apply Echo.sound (ws:=log a b d)
  cases a <;> cases b <;> cases d <;> decide +kernel

theorem effect (a d : Bool) : send a d ≠ send a (!d) := by
  intro e
  have v := congrArg Segment.value e
  cases a <;> cases d <;> revert v <;> decide +kernel

end Rule30.MovingReel.March.Switch
