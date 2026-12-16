import Rule30.MovingReelMarchPivotRay

/-!
Both command choices are checked against exactly the same loaded
payload. Reversing the one high bit always changes the returned pair.
-/
namespace Rule30.MovingReel.March.Pivot
open Echo (Has Runs Segment sound)
open Triple (passes)

def orders (d : Bool) := command d :: passes 4

def out (b x y : Bool) := (if b then y else x,!(x ^^ y))
def other (b x y : Bool) := if b then (x && !y,x) else (!x,!x || y)
def effect (b x y d : Bool) :=
  if d=key b x y then other b x y else out b x y

def inverse (b u v : Bool) := if b then ((!v) ^^ u,u) else (u,(!v) ^^ u)

theorem recover (b x y : Bool) : inverse b (out b x y).1 (out b x y).2=(x,y) := by
  cases b <;> cases x <;> cases y <;> rfl

theorem distinct (b x y : Bool) : other b x y≠out b x y := by
  cases b <;> cases x <;> cases y <;> decide +kernel

def stepLog (b x y d : Bool) : List (Nat × Segment) :=
  match b,x,y,d with
  | false,false,false,false => [
    (0x2013301,⟨30,0x1cbebca0⟩),
    (0x168f2e7,⟨28,0xfd178f7⟩),
    (0x301cd02,⟨32,0xcbbd98f7⟩),
    (0x3209807,⟨36,0xd6f7d8f7⟩),
    (0x1ffffff,⟨24,0x1598f7⟩)]
  | false,false,false,true => [
    (0x3003301,⟨30,0x13b58060⟩),
    (0x11927bd,⟨29,0x147f98f7⟩),
    (0xc41f94,⟨31,0x6aaf98f7⟩),
    (0x216601,⟨37,0x1ad74f98f7⟩),
    (0x3ffffff,⟨24,0xaf98f7⟩)]
  | false,false,true,false => [
    (0x3800380,⟨25,0x118bca0⟩),
    (0xf02131,⟨29,0x1833f8f7⟩),
    (0x204f01f,⟨31,0x41598f7⟩),
    (0x200380f,⟨36,0x3c6f7d8f7⟩),
    (0x1ffffff,⟨24,0x1598f7⟩)]
  | false,false,true,true => [
    (0xe00380,⟨25,0x11d8060⟩),
    (0x98703f,⟨26,0x36f98f7⟩),
    (0x243c10f,⟨28,0x74f98f7⟩),
    (0x278621f,⟨28,0xaaf98f7⟩),
    (0xb1e3ff,⟨24,0x4f98f7⟩)]
  | false,true,false,false => [
    (0x30018,⟨37,0x16b11e6060⟩),
    (0xc4ca8f,⟨38,0x1998c598f7⟩),
    (0x6b984c,⟨40,0x585577d8f7⟩),
    (0xc301ff,⟨40,0x22641598f7⟩),
    (0x3ffffff,⟨27,0x6f7d8f7⟩)]
  | false,true,false,true => [
    (0x2010018,⟨37,0xdcd1d8060⟩),
    (0x180413f,⟨40,0xaf2b6f98f7⟩),
    (0x10490a0,⟨47,0x69e5c74f98f7⟩),
    (0x1e4b003,⟨50,0x2b14a3aaf98f7⟩),
    (0x3ffffff,⟨37,0x1ad74f98f7⟩)]
  | false,true,true,false => [
    (0x303380,⟨28,0xa84aea0⟩),
    (0x324090,⟨35,0x6a0df98f7⟩),
    (0xd1c471,⟨37,0x85ef98f7⟩),
    (0x39000c9,⟨42,0x2a9d74f98f7⟩),
    (0x3ffffff,⟨29,0x1aaf98f7⟩)]
  | false,true,true,true => [
    (0x2e1380,⟨27,0x7f1e660⟩),
    (0xc3000e,⟨33,0x17003f8f7⟩),
    (0xc01ca2,⟨38,0x8cebd98f7⟩),
    (0x3c07c17,⟨38,0xf16f7d8f7⟩),
    (0x3ffffff,⟨25,0x1598f7⟩)]
  | true,false,false,false => [
    (0x2242605,⟨26,0x1d93060⟩),
    (0x207860f,⟨28,0x21d78f7⟩),
    (0xae6185,⟨30,0x15ef98f7⟩),
    (0x2015921,⟨35,0x1d74f98f7⟩),
    (0x17fffff,⟨24,0xaf98f7⟩)]
  | true,false,false,true => [
    (0xfe0603,⟨23,0x1d8060⟩),
    (0x98701b,⟨26,0x36f98f7⟩),
    (0x243c10f,⟨28,0x74f98f7⟩),
    (0x278621f,⟨28,0xaaf98f7⟩),
    (0xb1e3ff,⟨24,0x4f98f7⟩)]
  | true,false,true,false => [
    (0x3801e0f,⟨26,0x11e6060⟩),
    (0xe61203,⟨30,0x18c598f7⟩),
    (0x3080021,⟨38,0x185577d8f7⟩),
    (0xc3007f,⟨40,0x22641598f7⟩),
    (0x3ffffff,⟨27,0x6f7d8f7⟩)]
  | true,false,true,true => [
    (0x601e0f,⟨27,0x51d8060⟩),
    (0x9900f4,⟨31,0x2b6f98f7⟩),
    (0x212c201,⟨37,0x5c74f98f7⟩),
    (0x3011847,⟨41,0x14a3aaf98f7⟩),
    (0x3ffffff,⟨28,0x74f98f7⟩)]
  | true,true,false,false => [
    (0x223c90,⟨35,0x33febca0⟩),
    (0x11f81f,⟨36,0xefbd178f7⟩),
    (0x82842f,⟨40,0xd64bbd98f7⟩),
    (0x1e00085,⟨46,0x34c0d6f7d8f7⟩),
    (0x3ffffff,⟨33,0x641598f7⟩)]
  | true,true,false,true => [
    (0x3823c90,⟨33,0x1551d8060⟩),
    (0x1804103,⟨40,0xaf2b6f98f7⟩),
    (0x10490a0,⟨47,0x69e5c74f98f7⟩),
    (0x1e4b003,⟨50,0x2b14a3aaf98f7⟩),
    (0x3ffffff,⟨37,0x1ad74f98f7⟩)]
  | true,true,true,false => [
    (0x304981,⟨35,0x56f613060⟩),
    (0x8c02f8,⟨39,0x616b2cf8f7⟩),
    (0x200592b,⟨43,0x6763bd98f7⟩),
    (0x200b00f,⟨48,0x7af496f7d8f7⟩),
    (0x3ffffff,⟨35,0x641598f7⟩)]
  | true,true,true,true => [
    (0x1904981,⟨34,0x36b058060⟩),
    (0x33e4047,⟨35,0x5a7f98f7⟩),
    (0x1147e0f,⟨35,0x3cdaf98f7⟩),
    (0x21c07f,⟨37,0x1ad74f98f7⟩),
    (0x3ffffff,⟨24,0xaf98f7⟩)]

set_option maxHeartbeats 12000000
set_option maxRecDepth 8000

theorem dispatch (b x y d : Bool) : Runs (orders d) (payload b x y)
    (Duo.live (effect b x y d).1 (effect b x y d).2) := by
  apply sound (ws:=stepLog b x y d)
  cases b <;> cases x <;> cases y <;> cases d <;> decide +kernel

end Rule30.MovingReel.March.Pivot
