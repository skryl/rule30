import Rule30.Quad.GliderPulseFront

/-! When the control is late, the last 1,782 samples before the
latch takes over are determined by 3,564 upper and 1,771 lower
bits at opposite times. Reconstruct their ordinary light cone. -/
namespace Rule30.Quad.Glider.Pulse
open Packet Ruler Plan.Packed

def seam := 0x21d78317f1e265e5b49fa78cfb767b878f9e5006ceec49c1ffeef2b939fe0ef1aa1551eac691e3d713432508c60731c6434cce05c79cbe26a775bd15eaeb18bdb6a3a50c54e4b9f60c579ea45f68a1342924dddc368f3d75521f2d982a4e06f1920ab3549ab0cb0ad9c113838ad238a393aa73b676f57ea3a03c1957857042a4dbbd70cbd96d73f8e1316d0e2bec12db3d66fff444652d1c5155f21e4ec6bf30a1aff1aef943df698ce253fbe26590c65fb33480e66576056cb245aaadd6755f78ab1a478f5c4d0c9423181cc7190d3338171e72f89a9dd6f457abac62f6da8e94315392e7d8315e7a917da284d0a4937770da3cf5d5487cb660a9381bc6482acd5237784686fb4b1d64db39323d9647db168fb9909e81a60f155048e2a69ef442be8c0fee30b70093c3dfb1afbe1a4c89a16e678019c3b6abe72b621d78317f1e265e5b49fa78cfb767b878f9e5006ceec49c1ffeef2b939fe0ef1aa1551eac691e3d713432508c60731c6434cce05c79cbe26a775bd15eaeb18bdb6a3a50c54e4b9f60c579ea45f68a1342924dddc368f3d75521f2d982a4e06f1920ab3549ab0cb0ad9c113838ad238a393aa73b676f57ea3a03c1957857042a4dbbd46cda26b431c38bd47a6987fd642aef765935f23257f6cde2642d5a18a96233428a1cf32aaf3d7b4dea6064a4755290a94fc00e7a523f7afbdce2e5c89287d99562883f44b9167c298c763c63651314d32f0858334da0b2a4b51bc8e4fc9ad52963be520a03b7e859883429e976a9f94d3b42573b190fed8d1d442913cb52bea2ede2d360b8391d09f52ee75423a3f2097d2f0b7ab00c55da643879f4d5305c879d15e9acb7c3b522457fdee5afe6ee61b757d1941e4c5d59cf852bde96c0daec35d404086c1e799ebfc6c6424ca13213d5cd57475da660b00e0b290ebf

set_option maxRecDepth 64000
set_option maxHeartbeats 14000000

theorem upper : agree 3564
    (join 1 2524 (Tally.tile Threshold.idle 12) (Tally.tile Threshold.idle 12))
    (seam >>> 1771)=true := by decide +kernel

theorem lower : ∀ i : Fin 1771,(evolve seam 1782).testBit i.val=
    Latched.seed false (-1757+↑i.val) := by decide +kernel

theorem noneHere : rejects 5335 seam 1782 1771=true := by decide +kernel

def dark (d : Nat) :=
  if d<11 then (evolve seam (1771+d)).testBit (11-d) else Latched.col 1757 (d-11)

theorem still (d : Nat) : ¬∀ i : Fin 12,dark (d+i.val)=(1521:Nat).testBit i.val := by
  have cert : ∀ r : Fin 28, ¬∀ i : Fin 12,dark (r.val+i.val)=(1521:Nat).testBit i.val := by
    decide +kernel
  by_cases g : d<28
  · exact cert ⟨d,g⟩
  intro h
  apply cert ⟨11+(d-11)%17,by omega⟩
  intro i
  dsimp only
  rw [←h,dark,dark,if_neg (by omega),if_neg (by omega),Latched.col,Latched.col,
    Latched.read,Latched.read]
  congr 1
  omega

end Rule30.Quad.Glider.Pulse
