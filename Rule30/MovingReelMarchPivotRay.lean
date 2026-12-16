import Rule30.MovingReelMarchPivot

/-!
The incoming ray uses one common pad for all eight records.
The generated high bit enters a 13-cell command. The other
twelve bits agree for every payload.
-/
namespace Rule30.MovingReel.March.Pivot
open Echo (Has Runs Segment sound)
open Triple (passes)
open Drive (Command)

def command (d : Bool) : Command := ⟨0x2c49b66,0x552+4096*d.toNat,0x1306098⟩
def runway : Nat := 0x73926
def ray : Ray.Scan := ⟨24,0,0,runway+2^21*0x12f524edd284a⟩

def wide (b x y : Bool) : Segment :=
  match b,x,y with
  | false,false,false => ⟨53,0x6d1b24edd284a⟩
  | false,false,true => ⟨51,0x1bb24edd284a⟩
  | false,true,false => ⟨56,0x39deceb2dd284a⟩
  | false,true,true => ⟨51,0x52f524edd284a⟩
  | true,false,false => ⟨56,0x3cdfd6b2dd284a⟩
  | true,false,true => ⟨55,0x4b1eceb2dd284a⟩
  | true,true,false => ⟨56,0x4151b24edd284a⟩
  | true,true,true => ⟨56,0x5b44ceb2dd284a⟩

def wideLog (b x y : Bool) : List (Nat × Segment) :=
  match b,x,y with
  | false,false,false => [
    (0x24b3082,⟨54,0xb1eceb2dd284a⟩),
    (0x25b00ff,⟨53,0x6d1b24edd284a⟩)]
  | false,false,true => [
    (0x3064733,⟨51,0x344ceb2dd284a⟩),
    (0x104c8ff,⟨51,0x1bb24edd284a⟩)]
  | false,true,false => [
    (0x380400f,⟨55,0x4151b24edd284a⟩),
    (0x3d6a103,⟨56,0x39deceb2dd284a⟩)]
  | false,true,true => [
    (0x33c2001,⟨55,0x3cdfd6b2dd284a⟩),
    (0xc1f3ff,⟨51,0x52f524edd284a⟩)]
  | true,false,false => [
    (0xc1f3a1,⟨51,0x52f524edd284a⟩),
    (0xa94604,⟨56,0x3cdfd6b2dd284a⟩)]
  | true,false,true => [
    (0x5b008b,⟨54,0x26d1b24edd284a⟩),
    (0xe861cb,⟨55,0x4b1eceb2dd284a⟩)]
  | true,true,false => [
    (0x29c0b9,⟨53,0x19deceb2dd284a⟩),
    (0x211584d,⟨56,0x4151b24edd284a⟩)]
  | true,true,true => [
    (0x200487f,⟨53,0x1bb24edd284a⟩),
    (0x24190c7,⟨56,0x5b44ceb2dd284a⟩)]

def payload (b x y : Bool) : Segment :=
  match b,x,y with
  | false,false,false => ⟨24,0x8fd825⟩
  | false,false,true => ⟨18,0x29825⟩
  | false,true,false => ⟨28,0xa91a78b⟩
  | false,true,true => ⟨22,0x283b25⟩
  | true,false,false => ⟨21,0xa3a8b⟩
  | true,false,true => ⟨24,0x41a78b⟩
  | true,true,false => ⟨30,0x17bdd825⟩
  | true,true,true => ⟨29,0x749078b⟩

def before (b x y : Bool) : Segment :=
  let h := wide b x y
  ⟨21+h.width,runway+2^21*h.value⟩

def packet (b x y : Bool) : Segment :=
  let u := payload b x y
  ⟨13+u.width,(command (!(key b x y))).arm+2^13*u.value⟩

set_option maxHeartbeats 6500000
set_option maxRecDepth 8000

theorem expand (b x y : Bool) : Runs (passes 2) (triple b x y) (wide b x y) := by
  apply sound (ws:=wideLog b x y)
  cases b <;> cases x <;> cases y <;> decide +kernel

theorem shared (b x y : Bool) : Ray.valid ray (before b x y) (packet b x y)=true := by
  cases b <;> cases x <;> cases y <;> decide +kernel

end Rule30.MovingReel.March.Pivot
