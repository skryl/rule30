import Rule30.MovingReelMarchPackClock

/-!
Two generated operands and one supplied bit are mapped to the
eight Triple records. The first logical bit now depends on both
operands. The three sites read ten ticks later form a one-hot
code or its complement, including the zero word for 11.
-/
namespace Rule30.MovingReel.March.Pivot
open Echo (Has Runs Segment sound)
open Triple (record passes)
open ForwardLoom.Braid (view view_run)

def key (b x y : Bool) := b ^^ (x && !y)
def mid (b x y : Bool) := if b then y else !x
def high (b x y : Bool) := if b then x else !y
def triple (b x y : Bool) := record (key b x y) (mid b x y) (high b x y)
def sign (b x y : Bool) := (key b x y,b ^^ (!x && y),b ^^ (!x && !y))
def enter (b : Bool) : Ray.Scan :=
  ⟨9,25,if b then 0x9bb26a else 0x924806,Fifo.pair false false⟩

def entry (b x y : Bool) : Segment :=
  match b,x,y with
  | false,false,false => ⟨44,0xb7b8e924806⟩
  | false,false,true => ⟨43,0x7e0e924806⟩
  | false,true,false => ⟨39,0xc34924806⟩
  | false,true,true => ⟨37,0x1f4e924806⟩
  | true,false,false => ⟨44,0xb7b8e9bb26a⟩
  | true,false,true => ⟨43,0x7e0e9bb26a⟩
  | true,true,false => ⟨44,0xa8c349bb26a⟩
  | true,true,true => ⟨43,0x4ff4e9bb26a⟩

def entryLog (b x y : Bool) : List (Nat × Segment) :=
  match b,x,y with
  | false,false,false => [
    (0xc0c22,⟨51,0x52e96b2dd284a⟩),
    (0x5b002f,⟨54,0x26d1b24edd284a⟩),
    (0xfc8001,⟨59,0x14b1eceb2dd284a⟩),
    (0x32bffff,⟨50,0x2d1b24edd284a⟩)]
  | false,false,true => [
    (0x21c0003,⟨50,0x1dc96b2dd284a⟩),
    (0x200487f,⟨53,0x1bb24edd284a⟩),
    (0x24190c7,⟨56,0x5b44ceb2dd284a⟩),
    (0x203ffff,⟨50,0x1bb24edd284a⟩)]
  | false,true,false => [
    (0x3c0647,⟨42,0x30b10dd284a⟩),
    (0x20c001f,⟨47,0x226eb2dd284a⟩),
    (0x20c80a7,⟨51,0x151b24edd284a⟩),
    (0x22899fb,⟨50,0x1deceb2dd284a⟩)]
  | false,true,true => [
    (0x38602d6,⟨39,0x56b2dd284a⟩),
    (0x10e1c08,⟨44,0xf524edd284a⟩),
    (0x21401c1,⟨50,0xdfd6b2dd284a⟩),
    (0x215f3a1,⟨50,0x12f524edd284a⟩)]
  | true,false,false => [
    (0x1c40c22,⟨49,0x17ecdd0f9284a⟩),
    (0xe09e60,⟨52,0x449d6b2dd284a⟩),
    (0x309809f,⟨54,0x1caf524edd284a⟩),
    (0x2143fff,⟨50,0xdfd6b2dd284a⟩)]
  | true,false,true => [
    (0x984803,⟨49,0x14625d0f9284a⟩),
    (0x330e007,⟨52,0x6ae96b2dd284a⟩),
    (0x5b02e3,⟨54,0x26d1b24edd284a⟩),
    (0x111afff,⟨50,0x31eceb2dd284a⟩)]
  | true,true,false => [
    (0x3cc0810,⟨49,0x5de5bbb9284a⟩),
    (0x308466f,⟨50,0x2c8ed4edd284a⟩),
    (0x21044a8,⟨56,0x48226eb2dd284a⟩),
    (0x5c7fff,⟨50,0x151b24edd284a⟩)]
  | true,true,true => [
    (0x21e400c,⟨48,0xc5d5d0f9284a⟩),
    (0x30e1907,⟨50,0x3fc96b2dd284a⟩),
    (0xe0726,⟨54,0x201bb24edd284a⟩),
    (0x25647ff,⟨50,0x344ceb2dd284a⟩)]

set_option maxHeartbeats 6000000
set_option maxRecDepth 8000

theorem align (b x y : Bool) : Ray.valid (enter b) (Pack.ready x y) (entry b x y)=true := by
  cases b <;> cases x <;> cases y <;> decide +kernel

theorem store (b x y : Bool) : Runs (passes 4) (entry b x y) (triple b x y) := by
  apply sound (ws:=entryLog b x y)
  cases b <;> cases x <;> cases y <;> decide +kernel

theorem sites {b x y : Bool} {z : Row} (h : Has z (triple b x y)) :
    Triple.triple z=sign b x y := by
  rw [Triple.observe (a:=key b x y) (b:=mid b x y) (c:=high b x y) h]
  cases b <;> cases x <;> cases y <;> rfl

def decode (w : Bool × Bool × Bool) :=
  let (u,v,t) := w
  let b := (u && v) || (u && t) || (v && t)
  (b, !((v ^^ b) || (t ^^ b)), !((u ^^ b) || (t ^^ b)))

theorem full (b x y : Bool) : decode (sign b x y)=(b,x,y) := by
  cases b <;> cases x <;> cases y <;> rfl

end Rule30.MovingReel.March.Pivot
