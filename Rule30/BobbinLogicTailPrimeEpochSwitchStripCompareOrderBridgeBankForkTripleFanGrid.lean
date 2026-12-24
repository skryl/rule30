import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTripleFanUse

/-! Each east-moving characteristic through the 400/401 pair
carries every two-input Boolean function during its next 96
samples. Low byte first, each packed row gives 16 sample
offsets, indexed by the truth word in order 00, 10, 01, 11.
All entries are checked against the exact Rule 30 orbit. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Triple.Fan
open Phase.Arc (delay)
open Clock (Returns)
set_option maxRecDepth 10000
set_option maxHeartbeats 2200000

def track (b : Bool) := 400+b.toNat

def offsets : Bool → Nat → Nat
  | false,0 => 0x0418220128085a32021e200700191705
  | false,1 => 0x22020b041114011013000f12030c0728
  | false,2 => 0x12062001070b03090a0e041600023b0c
  | false,3 => 0x05170a032607000e080102300f1c0627
  | false,4 => 0x0422285a02200017180108321e071905
  | false,5 => 0x220b1101130f03070204141000120c28
  | false,6 => 0x122007030a04003b06010b090e16020c
  | false,7 => 0x050a260008020f061703070e01301c27
  | false,8 => 0x0428020018081e19225a201701320705
  | false,9 => 0x221113030214000c0b010f0704101228
  | false,10 => 0x12070a00060b0e022003043b0109160c
  | false,11 => 0x0526080f1707011c0a000206030e3027
  | false,12 => 0x0402181e22200107280008195a173205
  | false,13 => 0x221302000b0f04121103140c01071028
  | false,14 => 0x120a060e2004011607000b02033b090c
  | false,15 => 0x050817010a020330260f071c00060e27
  | true,0 => 0x000408190a021a1f060d220b30070109
  | true,1 => 0x000502172325060a09241d5f16012703
  | true,2 => 0x0018521002070e0304320601111c2b14
  | true,3 => 0x002e08050b1a1e0212042f1901330315
  | true,4 => 0x00080a1a062230010419021f0d0b0709
  | true,5 => 0x00022306091d16270517250a245f0103
  | true,6 => 0x0052020e0406112b1810070332011c14
  | true,7 => 0x00080b1e122f01032e051a0204193315
  | true,8 => 0x000a063004020d07081a2201191f0b09
  | true,9 => 0x002309160525240102061d27170a5f03
  | true,10 => 0x000204111807321c520e062b10030114
  | true,11 => 0x000b12012e1a0433081e2f0305021915
  | true,12 => 0x0006040d0822190b0a3002071a011f09
  | true,13 => 0x00090524021d175f2316250106270a03
  | true,14 => 0x00041832520610010211071c0e2b0314
  | true,15 => 0x00122e04082f05190b011a331e030215
  | _,_ => 0

def offset (b : Bool) (v w : Nat) := (offsets b v >>> (8*w)) &&& 255

def index (r s : Bool) := r.toNat+2*s.toNat

def present (v j : Nat) (r s : Bool) :=
  (evolve (program false false false) (752+v+delay 4 r s)).testBit j

theorem segment : Returns base 591 752 16 := by
  have g : word (program false false false) (752+16) 592=
      word (program false false false) 752 592 := by decide +kernel
  exact returns g

theorem remote (n : Nat) : 591<site n := by
  have e := (target n).outside (segment.times (2^n))
  omega

theorem checked : ∀b : Bool,∀v w : Fin 16,
    let d := offset b v.val w.val
    d<96 ∧ ∀r s : Bool,present (v.val+d) (track b+2*d) r s=w.val.testBit (index r s) := by
  decide +kernel

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Triple.Fan
