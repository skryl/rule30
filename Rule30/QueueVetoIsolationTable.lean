import Rule30.QueueVetoGateControl

/-! A pair of quiet histories cannot select opposite fifth bits
while agreeing at all thirteen other sites of a late warning. -/
namespace Rule30.QueueVeto.Gate
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open Packet Plan.Packed MovingLink Ancestry
variable {x : Row} {b : Int} {p t z : Nat}
namespace Dual

private def page : Nat → Nat
  | 0 => 0x2e082e2d1fc229340000000000782262c2c2c2c093e20b438ac38a80d9060a0000002900c31624a4a4a4a4050c58a00000000001e0d980000009c001ce8409090926000231900000000c0004a442024201e39882ab87c7c7c8c2c1c88e22222209060219b800000084700444d00000000080008b40000007c1c1c88b09090909020219ac3030303042ec48e0000001c1d833e346c6c6c6c22f8d6d151a151103a42d284c4c4c6402b49291818181200681c24005c0058031c4e800000000003c0b1c0000000001702c800140013006d1c9c000000480060506121212120028141c00000000000c2e300000000011d0ca80000003c03b86280e0e0e0e004410200000000000043820000000001e609a8000000000098267090a0907006a199c202020180068446000800060006110c00000000000422206060606002a111c00000000000822304040400000e3194000c00000024a440000000200002090040404000000604000000000007160c000000000008363
  | 1 => 0x5b1be619b8000000004fd826e000000000bf609b40000016c1f9866b2e2e2e2e0242112c000001640fda66e58574d100122913c0130003ffdba23056005654bf6e88c15475552e93120101c4f1c1cad837e414d4d4d41931201052525200038336340000014439f8b6c15151515042425307070713cb60df904e434e1b18be75c10905090bc191b500f0f0f4c7f6e88c1212d207493120100000004a6d83364125252524a2f8b6f1515151103a4252d1c711c03b60df90461b464398be75c115091512c191b50403f4040a02d64c05050510180b47304242424170646d4000000000000c3234040403f202d64c0484848483fa050d3c3e3c121fe85c40f4e4f4edc91d4f000250038cedc4b40e8ece8e7c91d4f00000000021dc0b3c000000005b702ce373837254edc4b40787878d966210b02836281ed98842c0d0d4d030c2ece9000000033606631c0bcccbc038198c702d2d2d322fc22940c4c4c4b064f88300e0e0e3070e4183ca4a4a4a4810c58f
  | 2 => 0x723bf699b9c1c5c1a4448944f0000006f376e48bdadbdac01ddb922f6a6a6a6e14c4403db5b5b400360cf8f1b1b1b6c38be35b909090908419054e0e0e0e6a0cc4103400000000160c38c0f0f0f650f6e48b99c019c00cfd966e66106662212251383d943c3cbdb922e1d1d1d5304c44038018c00008fda66e621062614122913c0000003c7db862e605460003f6e88c07540754f9312010
  | _ => 0

private def source : Nat → Nat
  | 0x1e => 5
  | 0x3e => 5
  | 0x5e => 5
  | 0x7a => 11
  | 0x9e => 5
  | 0xb6 => 12
  | 0xfe => 5
  | 0x11e => 5
  | 0x13e => 5
  | 0x15e => 5
  | 0x1b6 => 12
  | 0x1be => 5
  | 0x1de => 5
  | _ => 0

private def last : Nat := 0x5c0d730d5c0d680d5c0d5d0d5c0d640d5c0d5f0d5c0d5e0d5c0d5d0d5c0d5a0d


private def line (i : Nat) := page (i/48) >>> (62*(i%48))
private def proof : Chart where
  item := fun i =>
    let a := line i
    ⟨(a >>> 5) &&& 15,(a >>> 9) &&& 31,a &&& 31,(a >>> 14) &&& 65535⟩
  split := fun _ => false
  ref := fun i z => (line i >>> (30+8*z)) &&& 255

private def index (v i : Nat) :=
  if v=0x1f6 then (last >>> (8*i)) &&& 255 else source v

set_option maxHeartbeats 5000000 in
private theorem checked : ∀ i : Fin 116, proof.accepts i.val=true := by decide +kernel

def need (v : Nat) := if v.testBit 2 && v.testBit 3 then 6 else 3

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem sides : ∀ v∈words, ∀ i : Fin 32,
    let j := index v i.val
    let y := join 1 9 v i.val
    j<116 ∧ ((proof.item j).covers 3 19 14 y=true ∨
      (proof.item j).covers 3 (need v) 14 (y ^^^ 16)=true) := by decide +kernel

variable {y : Row} {d : Int} {a s : Nat}

theorem incompatible (l : Lower x b p) (r : Lower y d a) (q : Quiet x b t) (h : Quiet y d s)
    (e : (p+t)%13=3) (f : (a+s)%13=3) (k : 19≤t) (g : need z≤s)
    (m : z∈words) (i : Fin 32) (c : Has (run x t) (b+1) 14 (join 1 9 z i.val))
    (u : Has (run y s) (d+1) 14 (join 1 9 z i.val ^^^ 16)) : False := by
  obtain ⟨j,w⟩ := sides z m i
  have ok := Chart.sound checked j
  rcases w with v|v
  · exact Block.reject ok l q k c (by rw [e];exact v)
  exact Block.reject ok r h g u (by rw [f];exact v)

end Dual
end Rule30.QueueVeto.Gate
