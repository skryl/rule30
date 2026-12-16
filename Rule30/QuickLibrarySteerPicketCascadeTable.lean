import Rule30.QuickLibrarySteerPicketGate

namespace Rule30.Quick.Seven.Library.Steer.Picket.Cascade
open Packet Plan.Packed
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 2048
set_option maxRecDepth 12000

/-! A second physical station is seven sites farther east.
From page 13 the unedited idle case alternates pages 13 and 14.
An intervention at site 9 is possible on either page. -/

def states : List ((Nat × Nat) × Nat × List (Nat × Nat)) := [
  ((5,0x9),0,[]),
  ((5,0x19),0,[]),
  ((6,0x25),1,[(5,0x9),(5,0x19)]),
  ((8,0x9d),2,[(6,0x25)]),
  ((9,0x1bd),3,[(8,0x9d)]),
  ((11,0x4b5),4,[(9,0x1bd)]),
  ((12,0xab5),6,[(12,0xb3d)]),
  ((12,0xb3d),5,[(11,0x4b5)]),
  ((13,0x11b5),6,[(12,0xb3d)]),
  ((14,0x7fd),6,[(12,0xb3d)]),
  ((14,0xe5d),7,[(12,0xab5)]),
  ((15,0x55d),255,[(15,0x15f5),(15,0x35f5),(15,0x55f5),(15,0x75f5)]),
  ((15,0x5f5),255,[(15,0x1d5d),(15,0x3d5d),(15,0x5d5d),(15,0x7d5d)]),
  ((15,0xdf5),255,[(15,0x3d5d),(15,0x5d5d),(15,0x7d5d)]),
  ((15,0x15f5),255,[(15,0x1d5d),(15,0x5d5d)]),
  ((15,0x163d),255,[(15,0x3df5),(15,0x6df5),(15,0x7df5)]),
  ((15,0x1d5d),255,[(15,0xdf5),(15,0x4df5),(15,0x6df5)]),
  ((15,0x27b5),255,[(15,0x363d),(15,0x563d),(15,0x763d)]),
  ((15,0x355d),255,[(15,0x35f5),(15,0x55f5)]),
  ((15,0x35f5),255,[(15,0x3d5d),(15,0x5d5d)]),
  ((15,0x363d),255,[(15,0xdf5),(15,0x6df5)]),
  ((15,0x3d5d),255,[(15,0x15f5),(15,0x3df5),(15,0x7df5)]),
  ((15,0x3df5),255,[(15,0x1d5d),(15,0x355d),(15,0x755d)]),
  ((15,0x455d),255,[(15,0x5f5)]),
  ((15,0x4df5),255,[(15,0x1d5d),(15,0x5d5d)]),
  ((15,0x51f5),8,[(14,0xe5d)]),
  ((15,0x525d),7,[(13,0x11b5)]),
  ((15,0x55f5),255,[(15,0x5d5d)]),
  ((15,0x563d),255,[(15,0x6df5)]),
  ((15,0x5d5d),255,[(15,0x3df5),(15,0x7df5)]),
  ((15,0x5df5),255,[(15,0x355d),(15,0x755d)]),
  ((15,0x67b5),255,[(15,0x163d),(15,0x563d)]),
  ((15,0x6df5),255,[(15,0x55d),(15,0x455d)]),
  ((15,0x755d),255,[(15,0x35f5),(15,0x55f5),(15,0x75f5)]),
  ((15,0x75f5),255,[(15,0x3d5d),(15,0x5d5d),(15,0x7d5d)]),
  ((15,0x763d),255,[(15,0xdf5),(15,0x4df5),(15,0x6df5)]),
  ((15,0x7d5d),255,[(15,0x15f5),(15,0x35f5),(15,0x55f5),(15,0x75f5)]),
  ((15,0x7df5),255,[(15,0x1d5d),(15,0x3d5d),(15,0x5d5d),(15,0x7d5d)]),
  ((16,0xa5d),255,[(15,0x27b5),(15,0x67b5)]),
  ((16,0x11f5),8,[(14,0xe5d)]),
  ((16,0x4a5d),255,[(15,0x27b5),(15,0x67b5)]),
  ((16,0x895d),255,[(15,0x35f5)]),
  ((16,0x9f75),7,[(14,0x7fd)]),
  ((16,0xacdd),9,[(15,0x51f5)]),
  ((16,0xacfd),8,[(15,0x525d)]),
  ((17,0x1095d),255,[(15,0x5df5)]),
  ((17,0x11cfd),8,[(15,0x525d)]),
  ((17,0x1c5f5),255,[(16,0x895d)]),
  ((18,0xecdd),9,[(16,0x11f5)]),
  ((18,0x104fd),255,[(16,0x4a5d)]),
  ((18,0x1eff5),10,[(16,0xacdd),(18,0xecdd)]),
  ((18,0x204fd),255,[(16,0xa5d)]),
  ((18,0x23e3d),255,[(17,0x1c5f5)]),
  ((18,0x245f5),255,[(16,0x895d)]),
  ((18,0x2975d),11,[(18,0x1eff5)]),
  ((18,0x2f83d),8,[(16,0x9f75)]),
  ((19,0x20db5),9,[(18,0x2f83d)]),
  ((19,0x2a25d),10,[(19,0x20db5)]),
  ((19,0x43e3d),255,[(18,0x245f5),(19,0x445f5)]),
  ((19,0x445f5),255,[(17,0x1095d)]),
  ((19,0x53cfd),11,[(19,0x2a25d)]),
  ((19,0x6f8fd),12,[(18,0x2975d)]),
  ((20,0x847b5),255,[(18,0x23e3d)]),
  ((20,0x862fd),255,[(18,0x104fd)]),
  ((20,0xa8efd),255,[(20,0x862fd)]),
  ((20,0xaf8fd),12,[(18,0x2975d)]),
  ((21,0x62fd),255,[(18,0x204fd)]),
  ((21,0x13cfd),11,[(19,0x2a25d)]),
  ((21,0x28efd),255,[(20,0x862fd),(21,0x62fd)]),
  ((21,0xbca5d),255,[(20,0x847b5),(21,0x1047b5)]),
  ((21,0x1047b5),255,[(19,0x43e3d)]),
  ((21,0x1704fd),255,[(21,0xbca5d),(21,0x1bca5d)]),
  ((21,0x1bca5d),255,[(20,0x847b5)]),
  ((22,0x13efd),255,[(21,0x28efd),(22,0x128efd),(22,0x328efd)]),
  ((22,0x2f8fd),12,[(18,0x2975d)]),
  ((22,0x53efd),255,[(21,0x28efd),(22,0x128efd),(22,0x328efd)]),
  ((22,0x1062fd),255,[(21,0x1704fd)]),
  ((22,0x128efd),255,[(20,0x862fd)]),
  ((22,0x153efd),255,[(22,0x128efd)]),
  ((22,0x213efd),255,[(20,0xa8efd)]),
  ((22,0x253efd),255,[(21,0x28efd),(22,0x128efd),(22,0x328efd)]),
  ((22,0x328efd),255,[(20,0x862fd),(22,0x1062fd)]),
  ((22,0x353efd),255,[(22,0x128efd),(22,0x328efd)])
]
def sheet : Nat → Nat × List Nat
  | 0 => (26,[0x1487efd])
  | 1 => (26,[0xdcaefd])
  | 2 => (26,[0x1e4fafd,0x3e4fafd])
  | 3 => (26,[0x362efd,0x1362efd,0x2362efd,0x3362efd])
  | 4 => (26,[0x6c5afd,0xec5afd,0x16c5afd,0x26c5afd,0x2ec5afd,0x36c5afd,0x3ec5afd])
  | 5 => (26,[0x18defd,0xd8defd,0x198defd,0x1d8defd,0x218defd,0x2d8defd,0x318defd,0x398defd,0x3d8defd])
  | 6 => (26,[0x5cefd,0x35cefd,0x85cefd,0x105cefd,0x185cefd,0x1b5cefd,0x1c5cefd,0x205cefd,0x235cefd,0x245cefd,0x285cefd,0x335cefd,0x345cefd,0x385cefd,0x3b5cefd,0x3c5cefd])
  | 7 => (26,[0xa32fd,0x3e32fd,0x5e32fd,0x8a32fd,0x9e32fd,0xde32fd,0xfe32fd,0x15e32fd,0x18a32fd,0x1be32fd,0x1de32fd,0x1fe32fd,0x20a32fd,0x21e32fd,0x23e32fd,0x25e32fd,0x28a32fd,0x29e32fd,0x2de32fd,0x2fe32fd,0x31e32fd,0x33e32fd,0x35e32fd,0x38a32fd,0x3be32fd,0x3de32fd,0x3fe32fd])
  | 8 => (22,[0x13cfd,0x53cfd,0x153cfd,0x213cfd,0x253cfd,0x353cfd])
  | 9 => (25,[0x1497efd])
  | 10 => (25,[0xc67efd])
  | 11 => (25,[0x252efd,0x1a52efd])
  | 12 => (25,[0x73dafd,0xd3dafd,0x173dafd])
  | 13 => (25,[0x2aefd,0xeaefd,0x1eaefd,0x2eaefd,0x3aaefd,0x4b1efd,0x4eaefd,0x62aefd,0x6eaefd,0x7eaefd,0x8b1efd,0x8eaefd,0xab1efd,0xaeaefd,0xc2aefd,0xdeaefd,0xe2aefd,0xeeaefd,0xfaaefd,0xfeaefd,0x102aefd,0x10eaefd,0x11eaefd,0x12b1efd,0x12eaefd,0x13aaefd,0x14b1efd,0x14eaefd,0x162aefd,0x16eaefd,0x17eaefd,0x182aefd,0x18b1efd,0x18eaefd,0x19eaefd,0x1aeaefd,0x1baaefd,0x1c2aefd,0x1cb1efd,0x1ceaefd,0x1deaefd,0x1e2aefd,0x1eeaefd,0x1faaefd,0x1feaefd])
  | 14 => (25,[0x2fafd,0x1afafd,0x1efafd,0x2afafd,0x36fafd,0x3efafd,0x42fafd,0x4afafd,0x5efafd,0x66fafd,0x6afafd,0x76fafd,0x7afafd,0xaafafd,0xb6fafd,0xc2fafd,0xc6fafd,0xdafafd,0xdefafd,0xe6fafd,0xeafafd,0xfafafd,0xfefafd,0x102fafd,0x106fafd,0x10afafd,0x11afafd,0x11efafd,0x12afafd,0x136fafd,0x13efafd,0x142fafd,0x14afafd,0x15efafd,0x166fafd,0x16afafd,0x176fafd,0x17afafd,0x186fafd,0x18afafd,0x19afafd,0x1aafafd,0x1b6fafd,0x1befafd,0x1c2fafd,0x1c6fafd,0x1cafafd,0x1dafafd,0x1defafd,0x1e6fafd,0x1eafafd,0x1f6fafd,0x1fafafd,0x1fefafd])
  | _ => (0,[])

def names (p : Nat × Nat) (d : Nat) := states.any fun r => decide (p=r.1 ∧ d=r.2.1)

def ok (r : (Nat × Nat) × Nat × List (Nat × Nat)) :=
  let k := r.1.1
  let z := r.1.2
  let d := r.2.1
  let dest := r.2.2
  decide (2<k ∧ z.testBit 2=decide (d≠0)) &&
    (decide (d=0) || (Cone.variableTest (4+k) (join 1 4 15 z) 4 k dest &&
      dest.all fun p => decide (p.1≤k) && names p (tail d)))

set_option maxHeartbeats 60000000 in
theorem checked : states.all ok=true := by decide +kernel


def successor (i : Nat) := if i=14 then 13 else i+1
def late (i : Nat) (e : Bool) :=
  if i=8 then (if e then 255 else 11) else if i=13 then 8 else 12

def eligible (i : Nat) (e : Bool) := decide (i=8 ∨ (13≤i ∧ e=true))

def fit (k z i : Nat) (e : Bool) :=
  !eligible i e || states.any fun r =>
    decide (r.2.1=late i e ∧ r.1.1≤k ∧
      (toggle (k,z) e).2%2^r.1.1=r.1.2)

def audit (i : Nat) :=
  let k := (sheet i).1
  let target := sheet (successor i)
  (sheet i).2.all fun z =>
    decide (9<k ∧ z.testBit 2=true ∧ z.testBit 9=decide (i≠8)) &&
      (decide (i=8) || Cone.anyOf (4+k) (join 1 4 15 z) 4 target.1 target.2) &&
      (fit k z i false && fit k z i true)

private theorem c0 : audit 0=true := by decide +kernel
private theorem c1 : audit 1=true := by decide +kernel
private theorem c2 : audit 2=true := by decide +kernel
private theorem c3 : audit 3=true := by decide +kernel
private theorem c4 : audit 4=true := by decide +kernel
private theorem c5 : audit 5=true := by decide +kernel
private theorem c6 : audit 6=true := by decide +kernel
private theorem c7 : audit 7=true := by decide +kernel
private theorem c8 : audit 8=true := by decide +kernel
private theorem c9 : audit 9=true := by decide +kernel
private theorem c10 : audit 10=true := by decide +kernel
private theorem c11 : audit 11=true := by decide +kernel
private theorem c12 : audit 12=true := by decide +kernel
private theorem c13 : audit 13=true := by decide +kernel
private theorem c14 : audit 14=true := by decide +kernel

theorem allPages : ∀i : Fin 15,audit i.val=true := by
  rintro ⟨i,l⟩
  rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 by omega) with
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact c0
  · exact c1
  · exact c2
  · exact c3
  · exact c4
  · exact c5
  · exact c6
  · exact c7
  · exact c8
  · exact c9
  · exact c10
  · exact c11
  · exact c12
  · exact c13
  · exact c14

end Rule30.Quick.Seven.Library.Steer.Picket.Cascade
