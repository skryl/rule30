import Rule30.QuickLibrarySteerPicketAlarm

namespace Rule30.Quick.Seven.Library.Steer.Picket
open Packet Plan.Packed
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 2048
set_option maxRecDepth 12000

/-! Each prefix has an exact number of visits to a low, or
255 for perpetual silence. All transitions quantify over every
unspecified eastern extension. -/

def rows : List ((Nat × Nat) × Nat × List (Nat × Nat)) := [
  ((5,0x9),0,[]),
  ((5,0x19),0,[]),
  ((6,0x25),1,[(5,0x9),(5,0x19)]),
  ((8,0x9d),2,[(6,0x25)]),
  ((9,0x1bd),3,[(8,0x9d)]),
  ((11,0x4b5),4,[(9,0x1bd)]),
  ((12,0xab5),6,[(12,0xb3d)]),
  ((12,0xb3d),5,[(11,0x4b5)]),
  ((14,0x7fd),6,[(12,0xb3d)]),
  ((14,0x12b5),6,[(12,0xb3d)]),
  ((14,0x233d),7,[(14,0x12b5)]),
  ((15,0x55d),255,[(15,0x15f5),(15,0x35f5),(15,0x55f5),(15,0x75f5)]),
  ((15,0x5f5),255,[(15,0x1d5d),(15,0x3d5d),(15,0x5d5d),(15,0x7d5d)]),
  ((15,0xdf5),255,[(15,0x3d5d),(15,0x5d5d),(15,0x7d5d)]),
  ((15,0xe3d),255,[(15,0xdf5),(15,0x4df5),(15,0x6df5)]),
  ((15,0x15f5),255,[(15,0x1d5d),(15,0x5d5d)]),
  ((15,0x163d),255,[(15,0x3df5),(15,0x6df5),(15,0x7df5)]),
  ((15,0x1d5d),255,[(15,0xdf5),(15,0x4df5),(15,0x6df5)]),
  ((15,0x27b5),255,[(15,0x363d),(15,0x563d),(15,0x763d)]),
  ((15,0x355d),255,[(15,0x35f5),(15,0x55f5)]),
  ((15,0x35f5),255,[(15,0x3d5d),(15,0x5d5d)]),
  ((15,0x363d),255,[(15,0xdf5),(15,0x6df5)]),
  ((15,0x3d5d),255,[(15,0x15f5),(15,0x3df5),(15,0x7df5)]),
  ((15,0x3df5),255,[(15,0x1d5d),(15,0x355d),(15,0x755d)]),
  ((15,0x40b5),8,[(14,0x233d),(15,0x433d)]),
  ((15,0x433d),7,[(12,0xab5)]),
  ((15,0x455d),255,[(15,0x5f5)]),
  ((15,0x4df5),255,[(15,0x1d5d),(15,0x5d5d)]),
  ((15,0x4e3d),255,[(15,0x3df5),(15,0x7df5)]),
  ((15,0x545d),9,[(15,0x40b5)]),
  ((15,0x55f5),255,[(15,0x5d5d)]),
  ((15,0x563d),255,[(15,0x6df5)]),
  ((15,0x5d5d),255,[(15,0x3df5),(15,0x7df5)]),
  ((15,0x5df5),255,[(15,0x355d),(15,0x755d)]),
  ((15,0x67b5),255,[(15,0x163d),(15,0x563d)]),
  ((15,0x6df5),255,[(15,0x55d),(15,0x455d)]),
  ((15,0x6e3d),255,[(15,0x35f5),(15,0x75f5)]),
  ((15,0x755d),255,[(15,0x35f5),(15,0x55f5),(15,0x75f5)]),
  ((15,0x75f5),255,[(15,0x3d5d),(15,0x5d5d),(15,0x7d5d)]),
  ((15,0x763d),255,[(15,0xdf5),(15,0x4df5),(15,0x6df5)]),
  ((15,0x7d5d),255,[(15,0x15f5),(15,0x35f5),(15,0x55f5),(15,0x75f5)]),
  ((15,0x7df5),255,[(15,0x1d5d),(15,0x3d5d),(15,0x5d5d),(15,0x7d5d)]),
  ((16,0xa5d),255,[(15,0x27b5),(15,0x67b5)]),
  ((16,0x4a5d),255,[(15,0x27b5),(15,0x67b5)]),
  ((16,0x825d),255,[(15,0x27b5),(15,0x67b5)]),
  ((16,0x87b5),255,[(15,0xe3d),(15,0x4e3d)]),
  ((16,0x895d),255,[(15,0x35f5)]),
  ((16,0x933d),7,[(14,0x12b5)]),
  ((16,0x9e5d),7,[(14,0x12b5)]),
  ((16,0x9f75),7,[(14,0x7fd)]),
  ((17,0x7cfd),255,[(16,0x825d),(17,0x1025d)]),
  ((17,0x80b5),8,[(16,0x933d)]),
  ((17,0x945d),9,[(15,0x40b5)]),
  ((17,0x1025d),255,[(16,0x87b5),(17,0x107b5)]),
  ((17,0x107b5),255,[(15,0x6e3d)]),
  ((17,0x1095d),255,[(15,0x5df5)]),
  ((17,0x109f5),10,[(15,0x545d)]),
  ((17,0x114fd),255,[(16,0xa5d)]),
  ((17,0x1945d),9,[(15,0x40b5),(17,0x80b5)]),
  ((17,0x1c4fd),8,[(16,0x9e5d)]),
  ((17,0x1c5f5),255,[(16,0x895d)]),
  ((18,0x14fd),255,[(16,0x4a5d)]),
  ((18,0x104fd),255,[(16,0x4a5d)]),
  ((18,0x1795d),11,[(17,0x109f5),(18,0x209f5)]),
  ((18,0x209f5),10,[(17,0x945d),(17,0x1945d)]),
  ((18,0x23e3d),255,[(17,0x1c5f5)]),
  ((18,0x245f5),255,[(16,0x895d)]),
  ((18,0x2f83d),8,[(16,0x9f75)]),
  ((18,0x3795d),11,[(17,0x109f5)]),
  ((19,0x20db5),9,[(18,0x2f83d)]),
  ((19,0x2a25d),10,[(19,0x20db5)]),
  ((19,0x3a5f5),12,[(18,0x1795d),(18,0x3795d)]),
  ((19,0x43e3d),255,[(18,0x245f5),(19,0x445f5)]),
  ((19,0x445f5),255,[(17,0x1095d)]),
  ((19,0x4625d),10,[(19,0x20db5)]),
  ((19,0x53cfd),11,[(19,0x2a25d)]),
  ((19,0x5f2fd),255,[(17,0x114fd)]),
  ((20,0x33cfd),11,[(19,0x2a25d)]),
  ((20,0x696fd),255,[(19,0x5f2fd),(20,0x9f2fd)]),
  ((20,0x847b5),255,[(18,0x23e3d)]),
  ((20,0x862fd),255,[(18,0x104fd)]),
  ((20,0x9f2fd),255,[(18,0x14fd)]),
  ((20,0xa8efd),255,[(20,0x862fd)]),
  ((21,0x6be3d),13,[(19,0x3a5f5)]),
  ((21,0x7a5f5),12,[(18,0x3795d)]),
  ((21,0xa47b5),14,[(21,0x6be3d)]),
  ((21,0xbca5d),255,[(20,0x847b5),(21,0x1047b5)]),
  ((21,0x1047b5),255,[(19,0x43e3d)]),
  ((21,0x1704fd),255,[(21,0xbca5d),(21,0x1bca5d)]),
  ((21,0x1bca5d),255,[(20,0x847b5)]),
  ((21,0x1c4efd),255,[(20,0x9f2fd)]),
  ((22,0x1fafd),255,[(22,0xeaefd),(22,0x1aaefd),(22,0x1eaefd),(22,0x2eaefd),(22,0x3aaefd),(22,0x3eaefd)]),
  ((22,0x2aefd),255,[(22,0xafafd),(22,0x1afafd),(22,0x2afafd),(22,0x3afafd)]),
  ((22,0x2dcfd),11,[(19,0x4625d)]),
  ((22,0x2fafd),255,[(22,0xeaefd),(22,0x1eaefd),(22,0x2eaefd),(22,0x3eaefd)]),
  ((22,0x33efd),255,[(20,0xa8efd),(22,0x128efd),(22,0x328efd)]),
  ((22,0x6fafd),255,[(22,0x1eaefd),(22,0x2eaefd),(22,0x3eaefd)]),
  ((22,0xafafd),255,[(22,0xeaefd),(22,0x2eaefd)]),
  ((22,0xeaefd),255,[(22,0x6fafd),(22,0x26fafd),(22,0x36fafd)]),
  ((22,0x1062fd),255,[(21,0x1704fd)]),
  ((22,0x128efd),255,[(20,0x862fd)]),
  ((22,0x1aaefd),255,[(22,0x1afafd),(22,0x2afafd)]),
  ((22,0x1afafd),255,[(22,0x1eaefd),(22,0x2eaefd)]),
  ((22,0x1eaefd),255,[(22,0xafafd),(22,0x1efafd),(22,0x3efafd)]),
  ((22,0x1efafd),255,[(22,0xeaefd),(22,0x1aaefd),(22,0x3aaefd)]),
  ((22,0x22aefd),255,[(22,0x2fafd)]),
  ((22,0x26fafd),255,[(22,0xeaefd),(22,0x2eaefd)]),
  ((22,0x2afafd),255,[(22,0x2eaefd)]),
  ((22,0x2c4efd),255,[(20,0x9f2fd)]),
  ((22,0x2eaefd),255,[(22,0x1efafd),(22,0x3efafd)]),
  ((22,0x2efafd),255,[(22,0x1aaefd),(22,0x3aaefd)]),
  ((22,0x328efd),255,[(20,0x862fd),(22,0x1062fd)]),
  ((22,0x353efd),255,[(22,0x128efd),(22,0x328efd)]),
  ((22,0x36be3d),13,[(21,0x7a5f5)]),
  ((22,0x36fafd),255,[(22,0x2aefd),(22,0x22aefd)]),
  ((22,0x3aaefd),255,[(22,0x1afafd),(22,0x2afafd),(22,0x3afafd)]),
  ((22,0x3afafd),255,[(22,0x1eaefd),(22,0x2eaefd),(22,0x3eaefd)]),
  ((22,0x3eaefd),255,[(22,0xafafd),(22,0x1afafd),(22,0x2afafd),(22,0x3afafd)]),
  ((22,0x3efafd),255,[(22,0xeaefd),(22,0x1eaefd),(22,0x2eaefd),(22,0x3eaefd)]),
  ((23,0x42defd),255,[(21,0x1c4efd)]),
  ((23,0x65ca5d),15,[(21,0xa47b5),(23,0x7a47b5)]),
  ((23,0x7a47b5),14,[(21,0x6be3d),(22,0x36be3d)]),
  ((24,0x32aefd),255,[(22,0x3afafd)]),
  ((24,0x347efd),255,[(24,0x43aefd),(24,0xc3aefd)]),
  ((24,0x3694fd),16,[(23,0x65ca5d)]),
  ((24,0x43aefd),255,[(24,0x61fafd),(24,0xe1fafd)]),
  ((24,0x61fafd),255,[(22,0x22aefd),(24,0x32aefd)]),
  ((24,0x74aefd),255,[(22,0x2efafd)]),
  ((24,0x82defd),255,[(22,0x2c4efd)]),
  ((24,0xc3aefd),255,[(22,0x1fafd),(24,0x61fafd)]),
  ((24,0xe1fafd),255,[(22,0x22aefd)]),
  ((25,0x137c6fd),255,[(24,0x74aefd)])
]
def first : Bool → Bool → Bool → Bool → List (Nat × Nat)
  | false,false,false,false => [(23,0x42defd),(24,0x82defd)]
  | false,false,false,true => [(22,0x2dcfd)]
  | false,false,true,false => [(23,0x42defd),(24,0x82defd)]
  | false,false,true,true => [(22,0x2dcfd)]
  | false,true,false,false => [(20,0x33cfd)]
  | false,true,false,true => [(22,0x33efd)]
  | false,true,true,false => [(20,0x33cfd)]
  | false,true,true,true => [(22,0x33efd)]
  | true,false,false,false => [(24,0x347efd)]
  | true,false,false,true => [(17,0x7cfd)]
  | true,false,true,false => [(17,0x1c4fd)]
  | true,false,true,true => [(25,0x137c6fd)]
  | true,true,false,false => [(19,0x53cfd)]
  | true,true,false,true => [(22,0x353efd)]
  | true,true,true,false => [(24,0x3694fd)]
  | true,true,true,true => [(20,0x696fd)]

def tail (d : Nat) := if d=255 then 255 else d-1
def listed (p : Nat × Nat) (d : Nat) := rows.any fun r => decide (p=r.1 ∧ d=r.2.1)

def ok (r : (Nat × Nat) × Nat × List (Nat × Nat)) :=
  let k := r.1.1
  let z := r.1.2
  let d := r.2.1
  let dest := r.2.2
  decide (2<k ∧ z.testBit 2=decide (d≠0)) &&
    (decide (d=0) || (Cone.variableTest (4+k) (join 1 4 15 z) 4 k dest &&
      dest.all fun p => decide (p.1≤k) && listed p (tail d)))

set_option maxHeartbeats 60000000 in
theorem checked : rows.all ok=true := by decide +kernel

def code (s a b : Bool) :=
  (if s then 0x2e4c2fd else 0x1ffc2fd) |||
    (a.toNat <<< 12) ||| ((s && b).toNat <<< 13)

def pin (s a b : Bool) := !(a || (s && b))

def wait (s a b edit : Bool) :=
  if s then
    if edit then 255 else if a then (if b then 16 else 11) else (if b then 8 else 255)
  else if a != edit then 11 else 255

def toggle (p : Nat × Nat) (edit : Bool) :=
  (p.1,p.2 ^^^ (edit.toNat <<< 9))

def beginCheck (s a b e : Bool) :=
  let z := code s a b
  let dest := first s a b e
  let orig := dest.map fun p => toggle p e
  decide (z.testBit 2=true ∧ z.testBit 9=true ∧ z.testBit 12=a ∧
    z.testBit 13=(s && b)) &&
    Cone.variableTest 30 (join 1 4 15 z) 4 26 orig &&
    dest.all fun p => decide (9<p.1 ∧ p.1≤26 ∧
      (toggle p e).2.testBit 9=pin s a b) && listed p (wait s a b e)

theorem openCheck : ∀s a b e : Bool,beginCheck s a b e=true := by decide +kernel

end Rule30.Quick.Seven.Library.Steer.Picket
