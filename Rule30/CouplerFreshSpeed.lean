import Rule30.CouplerFresh
import Rule30.MovingReelMarchRay

/-! Seven short returns to the same live two-bit interface.
All definitions use the first physical site as the low bit. -/
namespace Rule30.Coupler.Fresh.Speed
open Center.Reverse (word)
open MovingReel.March
open ForwardLoom.Braid (view view_run)
open Echo (Has West Segment Runs route)
open Duo (live)
open Triple (passes)
set_option maxRecDepth 12000
set_option maxHeartbeats 2300000
set_option Elab.async false

variable {x y z p q : Row} {i j : Int} {m n k r s t u : Nat} {a b c d e f v h : Bool}

inductive Hop where
  | tick | arc | fan | swap | coil | ring | flip
  deriving DecidableEq, Repr

structure Order where
  prior : Nat
  scan : Ray.Scan
  post : Nat
  code : Nat

def order : Hop → Order
  | .tick => ⟨0,⟨0,0,0x0,0x4f98f7⟩,1,0xb1⟩
  | .arc => ⟨1,⟨8,8,0xa0,0xaaf98f7⟩,3,0x36⟩
  | .fan => ⟨2,⟨8,6,0x7,0x2d74f98f7⟩,4,0xe1⟩
  | .swap => ⟨2,⟨9,4,0x8,0x2d74f98f7⟩,3,0xd8⟩
  | .coil => ⟨2,⟨9,7,0x21,0x2d74f98f7⟩,3,0x2d⟩
  | .ring => ⟨2,⟨9,8,0x38,0x2d74f98f7⟩,3,0x9c⟩
  | .flip => ⟨2,⟨9,11,0x2f8,0x2d74f98f7⟩,3,0x27⟩

def slot (a b : Bool) := 2*(2*a.toNat+b.toNat)
def left (h : Hop) (a b : Bool) := (order h).code.testBit (slot a b+1)
def right (h : Hop) (a b : Bool) := (order h).code.testBit (slot a b)

structure Check where
  early : List (Nat × Segment)
  before : Segment
  after : Segment
  late : List (Nat × Segment)
  done : Segment

def table (h : Hop) (a b : Bool) : Check :=
  match h,a,b with
  | .tick,false,false =>
    ⟨[],⟨24,0x4f98f7⟩,⟨24,0x4f98f7⟩,
      [(0x12c64f5,⟨24,0xaf98f7⟩)],⟨24,0xaf98f7⟩⟩
  | .tick,false,true =>
    ⟨[],⟨24,0xaf98f7⟩,⟨24,0xaf98f7⟩,
      [(0xb1e1e3,⟨24,0x4f98f7⟩)],⟨24,0x4f98f7⟩⟩
  | .tick,true,false =>
    ⟨[],⟨24,0xf7d8f7⟩,⟨24,0xf7d8f7⟩,
      [(0x151ff08,⟨24,0x1598f7⟩)],⟨24,0x1598f7⟩⟩
  | .tick,true,true =>
    ⟨[],⟨24,0x1598f7⟩,⟨24,0x1598f7⟩,
      [(0x23f006f,⟨24,0xf7d8f7⟩)],⟨24,0xf7d8f7⟩⟩
  | .arc,false,false =>
    ⟨[(0x2786201,⟨28,0xaaf98f7⟩)],⟨28,0xaaf98f7⟩,⟨28,0xfc9f9a0⟩,
      [(0x326097,⟨31,0x5988d8f7⟩),
       (0x8c2038,⟨37,0x170bbd98f7⟩),
       (0x3ffffff,⟨24,0xf7d8f7⟩)],⟨24,0xf7d8f7⟩⟩
  | .arc,false,true =>
    ⟨[(0x243c10c,⟨28,0x74f98f7⟩)],⟨28,0x74f98f7⟩,⟨24,0x2679a0⟩,
      [(0x3cf0580,⟨26,0x3ef98f7⟩),
       (0x243c10f,⟨28,0x74f98f7⟩),
       (0x12c67ff,⟨24,0xaf98f7⟩)],⟨24,0xaf98f7⟩⟩
  | .arc,true,false =>
    ⟨[(0x600308,⟨32,0x641598f7⟩)],⟨32,0x641598f7⟩,⟨27,0x59239a0⟩,
      [(0x3300138,⟨32,0x1f4598f7⟩),
       (0x3080017,⟨38,0x185577d8f7⟩),
       (0x3ffffff,⟨25,0x1598f7⟩)],⟨25,0x1598f7⟩⟩
  | .arc,true,true =>
    ⟨[(0x30f006f,⟨25,0xf7d8f7⟩)],⟨25,0xf7d8f7⟩,⟨21,0x1815a0⟩,
      [(0x22c0bbf,⟨20,0x578f7⟩),
       (0x34c121,⟨25,0x1ef98f7⟩),
       (0xb1e1e7,⟨24,0x4f98f7⟩)],⟨24,0x4f98f7⟩⟩
  | .fan,false,false =>
    ⟨[(0x2786201,⟨28,0xaaf98f7⟩),
       (0x2209901,⟨34,0x2d74f98f7⟩)],⟨34,0x2d74f98f7⟩,⟨27,0x6899e47⟩,
      [(0x21e0497,⟨29,0x80468f7⟩),
       (0xb8040f,⟨33,0x162ef98f7⟩),
       (0x20003f3,⟨37,0x5c74f98f7⟩),
       (0x3ffffff,⟨24,0xaf98f7⟩)],⟨24,0xaf98f7⟩⟩
  | .fan,false,true =>
    ⟨[(0x243c10c,⟨28,0x74f98f7⟩),
       (0x278621f,⟨28,0xaaf98f7⟩)],⟨28,0xaaf98f7⟩,⟨26,0x3f27e47⟩,
      [(0x2780097,⟨29,0x10ca68f7⟩),
       (0x3030403,⟨35,0x6cf4f98f7⟩),
       (0x3008409,⟨42,0x23aaf98f7⟩),
       (0x3ffffff,⟨29,0x174f98f7⟩)],⟨29,0x174f98f7⟩⟩
  | .fan,true,false =>
    ⟨[(0x600308,⟨32,0x641598f7⟩),
       (0x3800003,⟨40,0x83c6f7d8f7⟩)],⟨40,0x83c6f7d8f7⟩,⟨34,0x1bc6e0547⟩,
      [(0x164720f,⟨35,0x68e9968f7⟩),
       (0x24c1205,⟨40,0x37e827d8f7⟩),
       (0x11485a1,⟨44,0x4baebbd98f7⟩),
       (0x3ffffff,⟨31,0x16f7d8f7⟩)],⟨31,0x16f7d8f7⟩⟩
  | .fan,true,true =>
    ⟨[(0x30f006f,⟨25,0xf7d8f7⟩),
       (0x600309,⟨32,0x641598f7⟩)],⟨32,0x641598f7⟩,⟨25,0x1648e47⟩,
      [(0xc02138,⟨31,0x3930b8f7⟩),
       (0xfc261f,⟨30,0x6bd98f7⟩),
       (0x2049923,⟨34,0x96f7d8f7⟩),
       (0x15fffff,⟨24,0x1598f7⟩)],⟨24,0x1598f7⟩⟩
  | .swap,false,false =>
    ⟨[(0x2786201,⟨28,0xaaf98f7⟩),
       (0x2209901,⟨34,0x2d74f98f7⟩)],⟨34,0x2d74f98f7⟩,⟨24,0x5bdc78⟩,
      [(0x21c2c23,⟨27,0x35f18f7⟩),
       (0x81424f,⟨31,0x62ef98f7⟩),
       (0xb1ffff,⟨24,0x4f98f7⟩)],⟨24,0x4f98f7⟩⟩
  | .swap,false,true =>
    ⟨[(0x243c10c,⟨28,0x74f98f7⟩),
       (0x278621f,⟨28,0xaaf98f7⟩)],⟨28,0xaaf98f7⟩,⟨23,0x3f078⟩,
      [(0x413807,⟨28,0xdf0d8f7⟩),
       (0x264380f,⟨30,0xbbd98f7⟩),
       (0x23f0fff,⟨24,0xf7d8f7⟩)],⟨24,0xf7d8f7⟩⟩
  | .swap,true,false =>
    ⟨[(0x600308,⟨32,0x641598f7⟩),
       (0x3800003,⟨40,0x83c6f7d8f7⟩)],⟨40,0x83c6f7d8f7⟩,⟨30,0x10d461a8⟩,
      [(0xf33907,⟨30,0x1e0e68f7⟩),
       (0x203027f,⟨32,0x274f98f7⟩),
       (0x12dffff,⟨24,0xaf98f7⟩)],⟨24,0xaf98f7⟩⟩
  | .swap,true,true =>
    ⟨[(0x30f006f,⟨25,0xf7d8f7⟩),
       (0x600309,⟨32,0x641598f7⟩)],⟨32,0x641598f7⟩,⟨22,0x27fa78⟩,
      [(0x308400c,⟨29,0x10598f7⟩),
       (0x30f07ff,⟨25,0xf7d8f7⟩),
       (0x151ff09,⟨24,0x1598f7⟩)],⟨24,0x1598f7⟩⟩
  | .coil,false,false =>
    ⟨[(0x2786201,⟨28,0xaaf98f7⟩),
       (0x2209901,⟨34,0x2d74f98f7⟩)],⟨34,0x2d74f98f7⟩,⟨27,0x2dee3a1⟩,
      [(0xe4024f,⟨30,0x376f98f7⟩),
       (0x2000383,⟨37,0x5c74f98f7⟩),
       (0x3ffffff,⟨24,0xaf98f7⟩)],⟨24,0xaf98f7⟩⟩
  | .coil,false,true =>
    ⟨[(0x243c10c,⟨28,0x74f98f7⟩),
       (0x278621f,⟨28,0xaaf98f7⟩)],⟨28,0xaaf98f7⟩,⟨26,0x1f83a1⟩,
      [(0x265c807,⟨28,0x24598f7⟩),
       (0x24bc0f,⟨30,0x1577d8f7⟩),
       (0x151ff7f,⟨24,0x1598f7⟩)],⟨24,0x1598f7⟩⟩
  | .coil,true,false =>
    ⟨[(0x600308,⟨32,0x641598f7⟩),
       (0x3800003,⟨40,0x83c6f7d8f7⟩)],⟨40,0x83c6f7d8f7⟩,⟨33,0x86a30d21⟩,
      [(0x278000f,⟨37,0x1b7f4978f7⟩),
       (0x210648f,⟨40,0x58cbbd98f7⟩),
       (0x3ffffff,⟨27,0x6f7d8f7⟩)],⟨27,0x6f7d8f7⟩⟩
  | .coil,true,true =>
    ⟨[(0x30f006f,⟨25,0xf7d8f7⟩),
       (0x600309,⟨32,0x641598f7⟩)],⟨32,0x641598f7⟩,⟨25,0x13fd3a1⟩,
      [(0x201809c,⟨31,0x47318f7⟩),
       (0x3311003,⟨36,0xc5aef98f7⟩),
       (0x1ffffff,⟨24,0x4f98f7⟩)],⟨24,0x4f98f7⟩⟩
  | .ring,false,false =>
    ⟨[(0x2786201,⟨28,0xaaf98f7⟩),
       (0x2209901,⟨34,0x2d74f98f7⟩)],⟨34,0x2d74f98f7⟩,⟨28,0x5bdc738⟩,
      [(0x380024f,⟨32,0x9adf98f7⟩),
       (0x2078180,⟨38,0xa75ef98f7⟩),
       (0x3ffffff,⟨25,0x14f98f7⟩)],⟨25,0x14f98f7⟩⟩
  | .ring,false,true =>
    ⟨[(0x243c10c,⟨28,0x74f98f7⟩),
       (0x278621f,⟨28,0xaaf98f7⟩)],⟨28,0xaaf98f7⟩,⟨27,0x3f0738⟩,
      [(0xe0000f,⟨33,0xdf4598f7⟩),
       (0x308002f,⟨38,0x185577d8f7⟩),
       (0x3ffffff,⟨25,0x1598f7⟩)],⟨25,0x1598f7⟩⟩
  | .ring,true,false =>
    ⟨[(0x600308,⟨32,0x641598f7⟩),
       (0x3800003,⟨40,0x83c6f7d8f7⟩)],⟨40,0x83c6f7d8f7⟩,⟨34,0x10d461a38⟩,
      [(0x2403907,⟨38,0xd4e0e68f7⟩),
       (0x3c00c07,⟨42,0x90274f98f7⟩),
       (0x3ffffff,⟨29,0x1aaf98f7⟩)],⟨29,0x1aaf98f7⟩⟩
  | .ring,true,true =>
    ⟨[(0x30f006f,⟨25,0xf7d8f7⟩),
       (0x600309,⟨32,0x641598f7⟩)],⟨32,0x641598f7⟩,⟨26,0x27fa738⟩,
      [(0x3c81801,⟨31,0x2108d8f7⟩),
       (0x303807f,⟨32,0xcbbd98f7⟩),
       (0x23f3fff,⟨24,0xf7d8f7⟩)],⟨24,0xf7d8f7⟩⟩
  | .flip,false,false =>
    ⟨[(0x2786201,⟨28,0xaaf98f7⟩),
       (0x2209901,⟨34,0x2d74f98f7⟩)],⟨34,0x2d74f98f7⟩,⟨31,0x2dee3af8⟩,
      [(0x380024f,⟨35,0xdf4598f7⟩),
       (0x308007f,⟨38,0x185577d8f7⟩),
       (0x3ffffff,⟨25,0x1598f7⟩)],⟨25,0x1598f7⟩⟩
  | .flip,false,true =>
    ⟨[(0x243c10c,⟨28,0x74f98f7⟩),
       (0x278621f,⟨28,0xaaf98f7⟩)],⟨28,0xaaf98f7⟩,⟨30,0x1f83af8⟩,
      [(0x228c807,⟨34,0x18af98f7⟩),
       (0x208dfff,⟨30,0x174f98f7⟩),
       (0x12c7fff,⟨24,0xaf98f7⟩)],⟨24,0xaf98f7⟩⟩
  | .flip,true,false =>
    ⟨[(0x600308,⟨32,0x641598f7⟩),
       (0x3800003,⟨40,0x83c6f7d8f7⟩)],⟨40,0x83c6f7d8f7⟩,⟨37,0x86a30d2f8⟩,
      [(0x203907,⟨42,0x340c40978f7⟩),
       (0x1cc8007,⟨46,0x3cb1741598f7⟩),
       (0x3ffffff,⟨33,0x1c6f7d8f7⟩)],⟨33,0x1c6f7d8f7⟩⟩
  | .flip,true,true =>
    ⟨[(0x30f006f,⟨25,0xf7d8f7⟩),
       (0x600309,⟨32,0x641598f7⟩)],⟨32,0x641598f7⟩,⟨29,0x13fd3af8⟩,
      [(0x20c009f,⟨33,0x52df98f7⟩),
       (0x2623821,⟨37,0xc45ef98f7⟩),
       (0x3ffffff,⟨24,0x4f98f7⟩)],⟨24,0x4f98f7⟩⟩

def valid (h : Hop) (a b : Bool) :=
  let d := order h
  let z := table h a b
  Echo.valid (live a b) z.before (passes d.prior) z.early &&
  Ray.valid d.scan z.before z.after &&
  Echo.valid z.after z.done (passes d.post) z.late &&
  decide (24≤z.done.width) &&
  z.done.value%2^24 == (live (left h a b) (right h a b)).value

set_option maxHeartbeats 29000000 in
theorem checked (h : Hop) (a b : Bool) : valid h a b=true := by
  cases h <;> cases a <;> cases b <;> decide +kernel

end Rule30.Coupler.Fresh.Speed
