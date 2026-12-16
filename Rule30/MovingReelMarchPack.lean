import Rule30.MovingReelMarchRay

/-!
Append one instruction bit to both generated Duo operands. A
seven-tick common transfer and four KEEP passes establish all
eight Triple records without inspecting the operands.
-/
namespace Rule30.MovingReel.March.Pack
open Cache (keep)
open Echo (Has Runs Segment sound)
open Triple (record passes)

def push (a : Bool) : Ray.Scan :=
  ⟨7,31,if a then 0x3f9e84a else 0x16c284a,Fifo.pair false false⟩

def ready (x y : Bool) : Segment :=
  match x,y with
  | false,false => ⟨31,0x574f98f7⟩
  | false,true => ⟨28,0xaaf98f7⟩
  | true,false => ⟨31,0x46f7d8f7⟩
  | true,true => ⟨32,0x641598f7⟩

def prefixLog (x y : Bool) : List (Nat × Segment) :=
  match x,y with
  | false,false => [
    (0x2786201,⟨28,0xaaf98f7⟩),
    (0x3e09901,⟨31,0x574f98f7⟩)]
  | false,true => [
    (0x243c10c,⟨28,0x74f98f7⟩),
    (0x278621f,⟨28,0xaaf98f7⟩)]
  | true,false => [
    (0x600308,⟨32,0x641598f7⟩),
    (0x1191f1f,⟨31,0x46f7d8f7⟩)]
  | true,true => [
    (0x30f006f,⟨25,0xf7d8f7⟩),
    (0x600309,⟨32,0x641598f7⟩)]

def first (a x y : Bool) : Segment :=
  match a,x,y with
  | false,false,false => ⟨52,0xaec27016c284a⟩
  | false,false,true => ⟨44,0xb27016c284a⟩
  | false,true,false => ⟨48,0x100d016c284a⟩
  | false,true,true => ⟨46,0xee7016c284a⟩
  | true,false,false => ⟨51,0x2ec2703f9e84a⟩
  | true,false,true => ⟨49,0x13b2703f9e84a⟩
  | true,true,false => ⟨42,0xd03f9e84a⟩
  | true,true,true => ⟨42,0x2e703f9e84a⟩

def packLog (a x y : Bool) : List (Nat × Segment) :=
  match a,x,y with
  | false,false,false => [
    (0x2083088,⟨59,0x2752e96b2dd284a⟩),
    (0x214d8d,⟨62,0x2366d1b24edd284a⟩),
    (0x870fa1,⟨64,0x514b1eceb2dd284a⟩),
    (0x3ffffff,⟨51,0x6d1b24edd284a⟩)]
  | false,false,true => [
    (0x1f000ef,⟨45,0x1a96b2dd284a⟩),
    (0x74a141,⟨49,0x51b24edd284a⟩),
    (0x29c0b8,⟨53,0x19deceb2dd284a⟩),
    (0x434fff,⟨50,0x151b24edd284a⟩)]
  | false,true,false => [
    (0x2127247,⟨50,0x1cd86b2dd284a⟩),
    (0x3814b7f,⟨48,0x9bb24edd284a⟩),
    (0x33e002f,⟨49,0x144ceb2dd284a⟩),
    (0x20015ff,⟨50,0x1bb24edd284a⟩)]
  | false,true,true => [
    (0x3045c19,⟨49,0xe816b2dd284a⟩),
    (0xc0f0d7,⟨50,0x2f524edd284a⟩),
    (0x602563,⟨54,0x20dfd6b2dd284a⟩),
    (0x215f3bf,⟨50,0x12f524edd284a⟩)]
  | true,false,false => [
    (0x3039930,⟨54,0x179c52b4dd284a⟩),
    (0x3804c1f,⟨56,0xd0bc96b2dd284a⟩),
    (0x3339211,⟨58,0x3e01bb24edd284a⟩),
    (0x255ffff,⟨50,0x344ceb2dd284a⟩)]
  | true,false,true => [
    (0x26601c,⟨54,0x5a852b4dd284a⟩),
    (0x39102ff,⟨53,0xac296b2dd284a⟩),
    (0x270acbf,⟨51,0x251b24edd284a⟩),
    (0x22899f7,⟨50,0x1deceb2dd284a⟩)]
  | true,true,false => [
    (0x3006107,⟨47,0x43d2b4dd284a⟩),
    (0x1c3c039,⟨49,0x12e96b2dd284a⟩),
    (0x5b0025,⟨54,0x26d1b24edd284a⟩),
    (0x111afff,⟨50,0x31eceb2dd284a⟩)]
  | true,true,true => [
    (0x20410c9,⟨48,0x2af2b4dd284a⟩),
    (0xf09800,⟨54,0x215016b2dd284a⟩),
    (0x7880ff,⟨54,0x392f524edd284a⟩),
    (0x2143fff,⟨50,0xdfd6b2dd284a⟩)]

set_option maxHeartbeats 4000000
set_option maxRecDepth 8000

theorem prepare (x y : Bool) : Runs (passes 2) (Duo.live x y) (ready x y) := by
  apply sound (ws:=prefixLog x y)
  cases x <;> cases y <;> decide +kernel

theorem align (a x y : Bool) : Ray.valid (push a) (ready x y) (first a x y)=true := by
  cases a <;> cases x <;> cases y <;> decide +kernel

theorem store (a x y : Bool) : Runs (passes 4) (first a x y) (record a (!y) (!x)) := by
  apply sound (ws:=packLog a x y)
  cases a <;> cases x <;> cases y <;> decide +kernel

end Rule30.MovingReel.March.Pack
