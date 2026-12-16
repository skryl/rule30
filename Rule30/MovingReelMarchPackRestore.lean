import Rule30.MovingReelMarchPack

/-!
The deeper read uses the installed bit to select the phase and
the pad. It never needs either of the two computed operands.
The returned pair is a permutation of the four possible states.
-/
namespace Rule30.MovingReel.March.Pack
open Echo (Has Runs Segment sound)
open Triple (record passes)

def pull (a : Bool) : Ray.Scan :=
  ⟨24,if a then 15 else 12,if a then 0x6820 else 0x85b,Triple.code a true true⟩

def left (a x y : Bool) := if a then !(x ^^ y) else x
def right (a x y : Bool) := if a then x else y ^^ x

def inverse (a u v : Bool) :=
  if a then (v,(!u) ^^ v) else (u,v ^^ u)

theorem recover (a x y : Bool) :
    inverse a (left a x y) (right a x y)=(x,y) := by
  cases a <;> cases x <;> cases y <;> decide +kernel

def last (a x y : Bool) : Segment :=
  match a,x,y with
  | false,false,false => ⟨23,0x7d885b⟩
  | false,false,true => ⟨23,0x5d885b⟩
  | false,true,false => ⟨20,0x9885b⟩
  | false,true,true => ⟨24,0x83b85b⟩
  | true,false,false => ⟨30,0x2483e820⟩
  | true,false,true => ⟨28,0x8d3e820⟩
  | true,true,false => ⟨30,0x20d3e820⟩
  | true,true,true => ⟨19,0x56820⟩

def pullLog (a x y : Bool) : List (Nat × Segment) :=
  match a,x,y with
  | false,false,false => [
    (0x3c0408e,⟨27,0x2ef98f7⟩),
    (0x1043803,⟨33,0x1c74f98f7⟩),
    (0x3900c82,⟨38,0xa3aaf98f7⟩),
    (0x3ffffff,⟨25,0x14f98f7⟩)]
  | false,false,true => [
    (0x331185e,⟨24,0x8f98f7⟩),
    (0x2124a21,⟨29,0x1ef98f7⟩),
    (0x104380f,⟨33,0x1c74f98f7⟩),
    (0x12fffff,⟨24,0xaf98f7⟩)]
  | false,true,false => [
    (0x350e14,⟨24,0x27d8f7⟩),
    (0x2133001,⟨30,0x2bbd98f7⟩),
    (0x2080dff,⟨30,0x16f7d8f7⟩),
    (0x151feff,⟨24,0x1598f7⟩)]
  | false,true,true => [
    (0xc1021b,⟨29,0xbbd98f7⟩),
    (0x2080cff,⟨30,0x16f7d8f7⟩),
    (0x24021cf,⟨33,0x641598f7⟩),
    (0x23dffff,⟨24,0xf7d8f7⟩)]
  | true,false,false => [
    (0x218a70c,⟨33,0x4598f7⟩),
    (0x308001f,⟨38,0x185577d8f7⟩),
    (0xc3007f,⟨40,0x22641598f7⟩),
    (0x3ffffff,⟨27,0x6f7d8f7⟩)]
  | true,false,true => [
    (0x2120241,⟨35,0x2fb9f98f7⟩),
    (0x3098fff,⟨31,0x574f98f7⟩),
    (0x184468,⟨37,0x23aaf98f7⟩),
    (0x3ffffff,⟨24,0x4f98f7⟩)]
  | true,true,false => [
    (0x303060b,⟨34,0x11cdf98f7⟩),
    (0x3f021bf,⟨32,0x45ef98f7⟩),
    (0x33a1fc8,⟨31,0x574f98f7⟩),
    (0x12cffff,⟨24,0xaf98f7⟩)]
  | true,true,true => [
    (0x228658,⟨24,0x88d8f7⟩),
    (0xc100d5,⟨29,0xbbd98f7⟩),
    (0x2080cff,⟨30,0x16f7d8f7⟩),
    (0x151feff,⟨24,0x1598f7⟩)]

set_option maxHeartbeats 6000000
set_option maxRecDepth 8000

theorem shared (a x y : Bool) :
    Ray.valid (pull a) (record a (!y) (!x)) (last a x y)=true := by
  cases a <;> cases x <;> cases y <;> decide +kernel

theorem restore (a x y : Bool) :
    Runs (passes 4) (last a x y) (Duo.live (left a x y) (right a x y)) := by
  apply sound (ws:=pullLog a x y)
  cases a <;> cases x <;> cases y <;> decide +kernel

end Rule30.MovingReel.March.Pack
