import Rule30.MarchSwitchExterior

namespace Rule30.MovingReel.March.Toggle
open Drive (Command)
open Cache (keep)
open Echo (Segment Has Runs West route field Agree)
open Duo (live)
open Center.Reverse (word)
open ForwardLoom.Braid (view view_run)
set_option maxRecDepth 10000
set_option maxHeartbeats 5600000
set_option Elab.async false

variable {p q z : Row} {a b c d : Bool} {n i : Nat}

/-! A generated header with lossless return of both operands.
Changing the top bit of the arm flips only the second result. -/

def stage := [keep,keep,Fifo.first]
def cmd (d : Bool) : Command := ⟨0x35cf344,9+4096*d.toNat,0x20833⟩
def orders (d : Bool) := cmd d :: List.replicate 4 keep

def relay (a b : Bool) : Nat :=
  match a,b with
  | false,false => 0xe3ef2000
  | false,true => 0x138a72000
  | true,false => 0x111a0d000
  | true,true => 0x47817000

def cargo (a b : Bool) : Nat :=
  match a,b with
  | false,false => 0xace43
  | false,true => 0xe91c3
  | true,false => 0x15369
  | true,true => 0x5acb5

def beforeLog (a b : Bool) : List (Nat × Segment) :=
  match a,b with
  | false,false => [
    (0x2786201,⟨28,0xaaf98f7⟩),
    (0x2209901,⟨34,0x2d74f98f7⟩),
    (0xcc987f,⟨33,0xe3ef2000⟩)]
  | false,true => [
    (0x243c10c,⟨28,0x74f98f7⟩),
    (0x278621f,⟨28,0xaaf98f7⟩),
    (0x2a09901,⟨33,0x138a72000⟩)]
  | true,false => [
    (0x600308,⟨32,0x641598f7⟩),
    (0x3800003,⟨40,0x83c6f7d8f7⟩),
    (0xdf2fff,⟨33,0x111a0d000⟩)]
  | true,true => [
    (0x30f006f,⟨25,0xf7d8f7⟩),
    (0x600309,⟨32,0x641598f7⟩),
    (0x411f1f,⟨33,0x47817000⟩)]

def afterLog (a b d : Bool) : List (Nat × Segment) :=
  match a,b,d with
  | false,false,false => [
    (0x209c848,⟨25,0xebfb8⟩),
    (0xcc10f,⟨29,0xc4598f7⟩),
    (0x26229e3,⟨30,0x1c77d8f7⟩),
    (0xc0977f,⟨29,0xbbd98f7⟩),
    (0x23f07ff,⟨24,0xf7d8f7⟩)]
  | false,false,true => [
    (0x534848,⟨25,0xeefa38⟩),
    (0x248003f,⟨29,0xc2bb8f7⟩),
    (0x380c8c7,⟨31,0xbbd98f7⟩),
    (0x2080fff,⟨30,0x16f7d8f7⟩),
    (0x151feff,⟨24,0x1598f7⟩)]
  | false,true,false => [
    (0x212c303,⟨24,0x793fb8⟩),
    (0x3020e47,⟨27,0x188d8f7⟩),
    (0xc100ff,⟨29,0xbbd98f7⟩),
    (0x2080cff,⟨30,0x16f7d8f7⟩),
    (0x151feff,⟨24,0x1598f7⟩)]
  | false,true,true => [
    (0x3030201,⟨27,0x4b58588⟩),
    (0x38799d,⟨27,0x7e598f7⟩),
    (0x2623807,⟨30,0x1c77d8f7⟩),
    (0xc0977f,⟨29,0xbbd98f7⟩),
    (0x23f07ff,⟨24,0xf7d8f7⟩)]
  | true,false,false => [
    (0x1c80d7,⟨23,0x2898b8⟩),
    (0x210c245,⟨28,0x61f98f7⟩),
    (0x243c13f,⟨28,0x74f98f7⟩),
    (0x278621f,⟨28,0xaaf98f7⟩),
    (0xb1e3ff,⟨24,0x4f98f7⟩)]
  | true,false,true => [
    (0x3cf247,⟨20,0x56fb8⟩),
    (0x1c58100,⟨26,0x3cb18f7⟩),
    (0x3c04177,⟨27,0x2ef98f7⟩),
    (0x1043803,⟨33,0x1c74f98f7⟩),
    (0x12fffff,⟨24,0xaf98f7⟩)]
  | true,true,false => [
    (0x38001ff,⟨21,0x12cfb8⟩),
    (0x2e0605,⟨26,0x37578f7⟩),
    (0x34c1ff,⟨25,0x1ef98f7⟩),
    (0x243c10b,⟨28,0x74f98f7⟩),
    (0x12c67ff,⟨24,0xaf98f7⟩)]
  | true,true,true => [
    (0xc3c003,⟨25,0x17e8988⟩),
    (0x3e73c20,⟨25,0x1af98f7⟩),
    (0x243c10d,⟨28,0x74f98f7⟩),
    (0x278621f,⟨28,0xaaf98f7⟩),
    (0xb1e3ff,⟨24,0x4f98f7⟩)]


def record (a b : Bool) : Segment := ⟨33,relay a b⟩
def payload (a b : Bool) : Segment := ⟨20,cargo a b⟩

theorem arrange (a b : Bool) : Runs stage (live a b) (record a b) := by
  apply Echo.sound (ws:=beforeLog a b)
  cases a <;> cases b <;> decide +kernel

theorem applyArm (a b d : Bool) :
    Runs (orders d) (payload a b) (live (!a) (b ^^ d)) := by
  apply Echo.sound (ws:=afterLog a b d)
  cases a <;> cases b <;> cases d <;> decide +kernel

end Rule30.MovingReel.March.Toggle
