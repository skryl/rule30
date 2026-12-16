import Rule30.HiddenTileHollyApexSextetTimes
import Rule30.HiddenTileHollyApexSextetGuard
import Rule30.HiddenTileHollyFourCore

/-! The 64 initial patches differ at six specified sites.
A real cell already has the answer at tick 679. At tick 1408
a moving shell carries that same bit to a stationary return. -/
namespace Rule30.TagRelay.Apex.Bank.Sextet
open HiddenTile
open HiddenTile.Holly.Home.Four (Nibble span shell Store)
open HiddenTile.Ivy.Bud (Stored)
open Fir (view)
open Plan.Packed (join)
open Rule30.Packet (evolve agree)

def stamp (v : Six) :=
  81600754241 + 1024*(v.val.testBit 0).toNat + 2048*(v.val.testBit 1).toNat +
  128*(v.val.testBit 2).toNat + 16*(v.val.testBit 3).toNat +
  32*(v.val.testBit 4).toNat + 4*(v.val.testBit 5).toNat

def patch : Nat := 0x4f1d9386f3ad306678f8d39736b98c9708f29185a44016c915648e19839f9cd472def29dfd32d916cf908ae909f15fd879d74c4f00b8a94d7824f36bf80eac3e4607bc20966e65f088099984c2d51ef4392deb7ecb184d75c62a5b9dbf48e5b3e2944782f8e785f1e77b75888ac5d7e912091e09733cebf679e9f146f1741d5ce07b4ffc04203caa9923347f846c9cee1a6255eb29c12161cd5d2539a9f909a75f1f79a8e6226fa76eee4e43cd95bf5203e29c7e7aa50965b073f8def84b8c2e0d3a2fba3b17c0b94e3f4e7b6b3cdfeddd031932e1077d7626a5d82443cd1c6235f7ead34f026d228aa88be0a
def edges : Nat := 0x66cce6636e66666665b358cc39959b0e56cc336330e5b0e58d98e58d836363666660ccc396c033996cdb983396e5996636c3600396c3399b9999999b0ee66666636ccccce63665b96cd66cd660ccc396c396e5b0d99959999996e65b36363666e58d5b3363983636c330e5558cc3359996ecd8ccccccc0d8d8d9958cc0db00ce60ce60d8d999999999999996656336cccc335b000e66ccd6c396e6636ccd8cd6c0333b336cce6599833330ce5b0e5b0d8cc3333359b30e636330e5b0cec3b3358cc0db9803665633333996cdb998ec36e666e58cccd8d9996c398d8e5b0366ccdb0d833330e636c36cccc0e636cccc0ce6396c3330cdb3303633039566e58cccd6665b358d58cce663b33b0cd8d8d5b333b3333330ecce60ccc399b980cc0d8d8ce663963999b359b3330ce66e58eccce60d99563303665633330e58d996636359996636c33b0ec3b3358d8d999966c3398ecd8d5b33b356ccec399b33636666
def supply := Direct.install 1408 1894 patch edges
def marked (v : Six) := (0x68808454c0356365 : Nat).testBit v.val
def arrive (v : Six) : Nibble := if marked v then 4 else 12

private abbrev Checks (v : Six) :=
  let a := join 1 1894 patch (stamp v)
  Receiver.history a edges 1408=true ∧
  (evolve a 679).testBit 1031=marked v ∧
  agree (span (arrive v)) (evolve a 1408) (shell (arrive v))=true

set_option maxRecDepth 60000
set_option maxHeartbeats 100000000
set_option Elab.async false

private theorem branch0 : Checks 0 := by decide +kernel
private theorem branch1 : Checks 1 := by decide +kernel
private theorem branch2 : Checks 2 := by decide +kernel
private theorem branch3 : Checks 3 := by decide +kernel
private theorem branch4 : Checks 4 := by decide +kernel
private theorem branch5 : Checks 5 := by decide +kernel
private theorem branch6 : Checks 6 := by decide +kernel
private theorem branch7 : Checks 7 := by decide +kernel
private theorem branch8 : Checks 8 := by decide +kernel
private theorem branch9 : Checks 9 := by decide +kernel
private theorem branch10 : Checks 10 := by decide +kernel
private theorem branch11 : Checks 11 := by decide +kernel
private theorem branch12 : Checks 12 := by decide +kernel
private theorem branch13 : Checks 13 := by decide +kernel
private theorem branch14 : Checks 14 := by decide +kernel
private theorem branch15 : Checks 15 := by decide +kernel
private theorem branch16 : Checks 16 := by decide +kernel
private theorem branch17 : Checks 17 := by decide +kernel
private theorem branch18 : Checks 18 := by decide +kernel
private theorem branch19 : Checks 19 := by decide +kernel
private theorem branch20 : Checks 20 := by decide +kernel
private theorem branch21 : Checks 21 := by decide +kernel
private theorem branch22 : Checks 22 := by decide +kernel
private theorem branch23 : Checks 23 := by decide +kernel
private theorem branch24 : Checks 24 := by decide +kernel
private theorem branch25 : Checks 25 := by decide +kernel
private theorem branch26 : Checks 26 := by decide +kernel
private theorem branch27 : Checks 27 := by decide +kernel
private theorem branch28 : Checks 28 := by decide +kernel
private theorem branch29 : Checks 29 := by decide +kernel
private theorem branch30 : Checks 30 := by decide +kernel
private theorem branch31 : Checks 31 := by decide +kernel
private theorem branch32 : Checks 32 := by decide +kernel
private theorem branch33 : Checks 33 := by decide +kernel
private theorem branch34 : Checks 34 := by decide +kernel
private theorem branch35 : Checks 35 := by decide +kernel
private theorem branch36 : Checks 36 := by decide +kernel
private theorem branch37 : Checks 37 := by decide +kernel
private theorem branch38 : Checks 38 := by decide +kernel
private theorem branch39 : Checks 39 := by decide +kernel
private theorem branch40 : Checks 40 := by decide +kernel
private theorem branch41 : Checks 41 := by decide +kernel
private theorem branch42 : Checks 42 := by decide +kernel
private theorem branch43 : Checks 43 := by decide +kernel
private theorem branch44 : Checks 44 := by decide +kernel
private theorem branch45 : Checks 45 := by decide +kernel
private theorem branch46 : Checks 46 := by decide +kernel
private theorem branch47 : Checks 47 := by decide +kernel
private theorem branch48 : Checks 48 := by decide +kernel
private theorem branch49 : Checks 49 := by decide +kernel
private theorem branch50 : Checks 50 := by decide +kernel
private theorem branch51 : Checks 51 := by decide +kernel
private theorem branch52 : Checks 52 := by decide +kernel
private theorem branch53 : Checks 53 := by decide +kernel
private theorem branch54 : Checks 54 := by decide +kernel
private theorem branch55 : Checks 55 := by decide +kernel
private theorem branch56 : Checks 56 := by decide +kernel
private theorem branch57 : Checks 57 := by decide +kernel
private theorem branch58 : Checks 58 := by decide +kernel
private theorem branch59 : Checks 59 := by decide +kernel
private theorem branch60 : Checks 60 := by decide +kernel
private theorem branch61 : Checks 61 := by decide +kernel
private theorem branch62 : Checks 62 := by decide +kernel
private theorem branch63 : Checks 63 := by decide +kernel

private theorem checks (v : Six) : Checks v := by
  have b : v=0 ∨ v=1 ∨ v=2 ∨ v=3 ∨ v=4 ∨ v=5 ∨ v=6 ∨ v=7 ∨
      v=8 ∨ v=9 ∨ v=10 ∨ v=11 ∨ v=12 ∨ v=13 ∨ v=14 ∨ v=15 ∨
      v=16 ∨ v=17 ∨ v=18 ∨ v=19 ∨ v=20 ∨ v=21 ∨ v=22 ∨ v=23 ∨
      v=24 ∨ v=25 ∨ v=26 ∨ v=27 ∨ v=28 ∨ v=29 ∨ v=30 ∨ v=31 ∨
      v=32 ∨ v=33 ∨ v=34 ∨ v=35 ∨ v=36 ∨ v=37 ∨ v=38 ∨ v=39 ∨
      v=40 ∨ v=41 ∨ v=42 ∨ v=43 ∨ v=44 ∨ v=45 ∨ v=46 ∨ v=47 ∨
      v=48 ∨ v=49 ∨ v=50 ∨ v=51 ∨ v=52 ∨ v=53 ∨ v=54 ∨ v=55 ∨
      v=56 ∨ v=57 ∨ v=58 ∨ v=59 ∨ v=60 ∨ v=61 ∨ v=62 ∨ v=63 := by
    decide +revert +kernel
  rcases b with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> rw [h]
  · exact branch0
  · exact branch1
  · exact branch2
  · exact branch3
  · exact branch4
  · exact branch5
  · exact branch6
  · exact branch7
  · exact branch8
  · exact branch9
  · exact branch10
  · exact branch11
  · exact branch12
  · exact branch13
  · exact branch14
  · exact branch15
  · exact branch16
  · exact branch17
  · exact branch18
  · exact branch19
  · exact branch20
  · exact branch21
  · exact branch22
  · exact branch23
  · exact branch24
  · exact branch25
  · exact branch26
  · exact branch27
  · exact branch28
  · exact branch29
  · exact branch30
  · exact branch31
  · exact branch32
  · exact branch33
  · exact branch34
  · exact branch35
  · exact branch36
  · exact branch37
  · exact branch38
  · exact branch39
  · exact branch40
  · exact branch41
  · exact branch42
  · exact branch43
  · exact branch44
  · exact branch45
  · exact branch46
  · exact branch47
  · exact branch48
  · exact branch49
  · exact branch50
  · exact branch51
  · exact branch52
  · exact branch53
  · exact branch54
  · exact branch55
  · exact branch56
  · exact branch57
  · exact branch58
  · exact branch59
  · exact branch60
  · exact branch61
  · exact branch62
  · exact branch63


theorem captured {x y : Row} {v : Six} (g : Stored x (supply y) 952 (stamp v)) :
    run x 679 (-184)=marked v ∧ Store (view (run x 1408) (-486)) y (arrive v) := by
  obtain ⟨a,b,c⟩ := checks v
  have h := placed (t:=1408) (w:=1894) (z:=patch) (c:=edges) g
  have r := (h.after (m:=1032) 679 (by decide)) 1031 (by decide)
  refine ⟨r.symm.trans b,?_⟩
  have l : span (arrive v)+2*1408 ≤ 1894+952 :=
    (by decide +kernel : ∀i : Nibble,span i+2*1408 ≤ 1894+952) _
  exact transmit (t:=1408) (w:=1894) (z:=patch) (c:=edges) g a c l

theorem exact (v : Six) : marked v=true ↔ ∃t,atPop v t=[] := by
  have f : marked v=true ↔ stop v≠0 := by decide +revert +kernel
  rw [f]
  exact ⟨fun z => ⟨stop v,(times _ _).mpr ⟨z,Nat.le_refl _⟩⟩,
    fun ⟨k,h⟩ => ((times v k).mp h).1⟩

end Rule30.TagRelay.Apex.Bank.Sextet
