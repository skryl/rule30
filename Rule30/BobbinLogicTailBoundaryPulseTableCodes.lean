import Rule30.BobbinLogicTailBoundaryPulseLookup

/-! A passive program for every Boolean function of three address
bits. The 454 easternmost rays are common. Each choice below is a
20-bit description for a further 340 rays. None of the codes use
the input address. -/
namespace Rule30.Grid.Revisit.Visit.Quad.Pulse.Beat.Toggle.Meet.Lane.Echo.Post
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field Saturate
open Three (western)
open Ruler (frame)
open Twin.Stage
set_option maxHeartbeats 6000000
set_option maxRecDepth 10000
set_option Elab.async false

namespace Lookup
open TwentyThree.ArrayBit.Parallel.Ripple (history)


def choices : List Nat := [
  0xb6f80,0xb7a60,0xaf720,0xaf780,0x67f40,0xbbe20,0xbbe80,0xabf80,
  0xbb660,0xbb720,0xb9ce0,0xbbd80,0xbb4e0,0xbb780,0x67ae0,0x73ea0,
  0x7e6a0,0xb7780,0xb7720,0xbd780,0xbdd20,0xbcce0,0x7cea0,0xaef80,
  0xbcf10,0xb7e80,0xafd80,0xbde80,0x7f340,0xa7ce0,0xb7d80,0xafe80,
  0x4fd48,0x4fa68,0x4d578,0x4fae0,0x4d5f0,0x4f5d0,0x4f5b0,0x4d5e8,
  0x4f5e0,0x4d3f0,0x81fe8,0x4f478,0x4d3d8,0x4fa38,0x4f784,0x4fab0,
  0xbf830,0xbf700,0xbf920,0xbf610,0xbf520,0xbfc20,0xbec30,0xbfa20,
  0xbf620,0xbed20,0x4fea0,0x4ff40,0xbea60,0xbee20,0xbee80,0xbed80,
  0xfb2a0,0xe3f40,0xe3ea0,0xfe340,0xf6740,0xfd340,0x9bf80,0xfe8a0,
  0xf8f40,0x8ff80,0xecf40,0xbf8a0,0xfe940,0x8fe60,0x8f9e0,0xfd940,
  0xf1ea0,0x7f8a0,0xe8be0,0xf1e90,0xf7340,0xb8be0,0xf1d60,0xef2a0,
  0x8ff40,0xf1ae0,0xf4ea0,0xdf160,0x8e7d0,0xbf940,0xef160,0xee560,
  0x1ff40,0xb35e0,0xdcf40,0xdf340,0xdcd60,0xbf340,0x9fd20,0x9fe80,
  0x97ce0,0x9f780,0x9f4d0,0xb9ea0,0xdcea0,0x97e60,0xc7f40,0x9f720,
  0x9fb20,0xb3ea0,0x9ee60,0x9ef80,0xa7d60,0x9dce0,0x9de60,0x8afe0,
  0x72be0,0xa7f40,0xb3ae0,0xbce90,0xbcea0,0x15fe0,0xbcd30,0xa7ad0,
  0x57ce0,0x57f10,0x57e60,0x4f370,0x57cb0,0x5bca8,0x587f0,0x5bcb0,
  0x5be50,0x5be60,0x50ff0,0x5bf80,0x579e0,0x5bcd0,0x5b9e0,0x4f3e0,
  0x563f0,0x4fe50,0x578e8,0x54ef0,0x4fe30,0x4fe60,0x4fce0,0x4ff80,
  0x547f0,0x54fb0,0x4f8f0,0x4f970,0x54f98,0x567e0,0x572f0,0x4f9e0,
  0x5a7c8,0x49fe0,0x5f660,0x7fe0,0x4cef0,0x5de60,0x5de50,0x5a7e0,
  0x5d9d0,0x5c7e0,0x5c770,0x5d9e0,0x5c7d0,0x49f68,0x5dcd0,0x5dce0,
  0x5f780,0x5fe80,0x51fe0,0x5f8e0,0x5fd80,0x5e3e0,0x5ef80,0x5ee60,
  0x5d370,0x5e9e0,0x5e9b0,0x5f4d0,0x5ece0,0x5e970,0x5fb20,0x5ecb0,
  0x7fa20,0x7a9e0,0x7f920,0x7be20,0x7be80,0x7bd20,0x7f620,0x7e8e0,
  0x7f700,0x6bf80,0x7e780,0x7ee20,0x6f780,0x7eb20,0x7f0e0,0x6bce0,
  0x6fd80,0x6ee60,0x6fe80,0x7d780,0x7cce0,0x6ef80,0x7dd20,0x6dce0,
  0x2fe60,0x2f9e0,0x2fce0,0x7b720,0x31fe0,0x7de20,0x2ff80,0x6a7e0,
  0x77660,0x77e20,0x77650,0x3de60,0x77780,0x77e80,0x778e0,0x77720,
  0x77d20,0x753e0,0x3c7e0,0x70fe0,0x77c60,0x73c68,0x769d0,0x75ce0,
  0x3b9e0,0x3fe20,0x76e50,0x76e60,0x3f780,0x3ef80,0x3f4e0,0x76f80,
  0x3a5f0,0x3a7e0,0x3b2f0,0x3a7d0,0x3b3e0,0x3bf80,0x3f8e0,0x3be60]

def tailBits : Nat → Nat → Nat
  | 0,_ => 0
  | k+1,w =>
    let b := w.testBit 0
    Field.raw b ||| (tailBits k (w >>> 1) <<< extent b)

def code (i : Nat) : Nat :=
  0x3e2ea3e2ea3e2ea3e28f8ba8f8ba8f8a3e28f8a3e2ea3e2ea3e2ea3e2ea3e2ea3e28f8a3e28f8ba8f8a3e28f8ba8f8ba8f8ba8f8a3e28f8ba8
    ||| (tailBits 20 (choices.getD i 0) <<< 454)

private theorem batch0 : ∀i : Fin 16,
    valid 792 470 8 (0+i.val) (code (0+i.val))=true := by decide +kernel

private theorem batch1 : ∀i : Fin 16,
    valid 792 470 8 (16+i.val) (code (16+i.val))=true := by decide +kernel

private theorem batch2 : ∀i : Fin 16,
    valid 792 470 8 (32+i.val) (code (32+i.val))=true := by decide +kernel

private theorem batch3 : ∀i : Fin 16,
    valid 792 470 8 (48+i.val) (code (48+i.val))=true := by decide +kernel

private theorem batch4 : ∀i : Fin 16,
    valid 792 470 8 (64+i.val) (code (64+i.val))=true := by decide +kernel

private theorem batch5 : ∀i : Fin 16,
    valid 792 470 8 (80+i.val) (code (80+i.val))=true := by decide +kernel

private theorem batch6 : ∀i : Fin 16,
    valid 792 470 8 (96+i.val) (code (96+i.val))=true := by decide +kernel

private theorem batch7 : ∀i : Fin 16,
    valid 792 470 8 (112+i.val) (code (112+i.val))=true := by decide +kernel

private theorem batch8 : ∀i : Fin 16,
    valid 792 470 8 (128+i.val) (code (128+i.val))=true := by decide +kernel

private theorem batch9 : ∀i : Fin 16,
    valid 792 470 8 (144+i.val) (code (144+i.val))=true := by decide +kernel

private theorem batch10 : ∀i : Fin 16,
    valid 792 470 8 (160+i.val) (code (160+i.val))=true := by decide +kernel

private theorem batch11 : ∀i : Fin 16,
    valid 792 470 8 (176+i.val) (code (176+i.val))=true := by decide +kernel

private theorem batch12 : ∀i : Fin 16,
    valid 792 470 8 (192+i.val) (code (192+i.val))=true := by decide +kernel

private theorem batch13 : ∀i : Fin 16,
    valid 792 470 8 (208+i.val) (code (208+i.val))=true := by decide +kernel

private theorem batch14 : ∀i : Fin 16,
    valid 792 470 8 (224+i.val) (code (224+i.val))=true := by decide +kernel

private theorem batch15 : ∀i : Fin 16,
    valid 792 470 8 (240+i.val) (code (240+i.val))=true := by decide +kernel

theorem covered (i : Nat) (l : i<256) : valid 792 470 8 i (code i)=true := by
  have g (q : Fin 16) (r : Fin 16) :
      valid 792 470 8 (16*q.val+r.val) (code (16*q.val+r.val))=true := by
    match q with
    | ⟨0,_⟩ => exact batch0 r
    | ⟨1,_⟩ => exact batch1 r
    | ⟨2,_⟩ => exact batch2 r
    | ⟨3,_⟩ => exact batch3 r
    | ⟨4,_⟩ => exact batch4 r
    | ⟨5,_⟩ => exact batch5 r
    | ⟨6,_⟩ => exact batch6 r
    | ⟨7,_⟩ => exact batch7 r
    | ⟨8,_⟩ => exact batch8 r
    | ⟨9,_⟩ => exact batch9 r
    | ⟨10,_⟩ => exact batch10 r
    | ⟨11,_⟩ => exact batch11 r
    | ⟨12,_⟩ => exact batch12 r
    | ⟨13,_⟩ => exact batch13 r
    | ⟨14,_⟩ => exact batch14 r
    | ⟨15,_⟩ => exact batch15 r
    | ⟨q+16,h⟩ => omega

  have w := g ⟨i/16,by omega⟩ ⟨i%16,by omega⟩
  dsimp only at w
  rwa [show 16*(i/16)+i%16=i by omega] at w

end Lookup
end Rule30.Grid.Revisit.Visit.Quad.Pulse.Beat.Toggle.Meet.Lane.Echo.Post
