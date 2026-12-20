import Rule30.LampStopBorrowToggleContactStridePort

/-!
A release cell, an independent mode and a three-bit register occupy
five consecutive rays. During a dormant interval they compute one
of four permutations. One branch adds three modulo eight.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Guard.Octet
open Ruler (frame)
open Packet (Has agree evolve)
open Weighted (chunk)
set_option Elab.async false
set_option maxHeartbeats 150000000
set_option maxRecDepth 60000

abbrev Data := Fin 8

def advance (b d : Bool) (q : Data) : Data :=
  if b then
    if d then q + 3
    else [5,6,3,4,1,2,7,0][q.val]!
  else
    if d then [4,7,2,5,0,3,6,1][q.val]!
    else [4,3,2,1,0,7,6,5][q.val]!

def key (b d : Bool) (q : Data) :=
  b.toNat+2*(q.val%2)+4*d.toNat+8*(q.val/2)
def code (b d : Bool) (q : Data) :=
  0x133929aebfc40+
    ((0x3c53f059d92cd7c1519a3411e0ddf82495d1d5bb >>> (5*key b d q))%32)
def output (b d : Bool) (q : Data) :=
  16*b.toNat+8*(q.val%2)+4*d.toNat+2*(q.val/2%2)+q.val/4
def pack (b d : Bool) (q : Data) (l v : Bool) :=
  Plan.Packed.join 1 53 (code b d q) (Parity.phase l v)
def roll (x : Nat) : Nat → Nat
  | 0 => x
  | k+1 => evolve (Plan.Packed.join 1 53 (roll x k) (clock (6+k))) 1 % (2^53)
theorem both : ∀b d : Bool,∀q : Data,advance b d (advance b d q)=
    if b then (if d || q.val%2=1 then q+6 else q+2) else q := by decide +kernel

theorem receive : ∀b d l v : Bool,∀q : Data,
    let u := chunk 69 (pack b d q l v) 14
    5≤u.1 ∧ agree 5 u.2 (output (Stride.output b l v) d q)=true := by decide +kernel

-- At each of the 129 boundaries the upper 48 cells are shared.
-- The packed lower table records all 32 possible five-cell words.
def upper := 0x99c94d75fe25b3301c10940243f199d33466363a65f4bb1099fd609e4255b3053a33a19243c95fb9d1e6361d02c8dec099cb6c1931a5b3337519ba1243f3da7941f63639e6683fb099ff024f04a5b307741107b243cb4f2ba386361e21b1b06099c94eec94e5b3301f217fe243f19b039036363a66f548a099fd632f3965b3053991c2f243c95c7ac2a6361d01d6798099cb6faa6f55b3337765324243f3d89ae1863639e419664099ff00b2fa75b3077761e4b243cb4ca2a826361e233de44099c94d6c85c5b3301c0e7ea243f199c88bd6363a65e31d9099fd608220d5b3053a27249243c95fa95696361d02d69f8099cb6c0e46d5b33375040a6243f3da6cb4f63639e674719099ff0251b195b3077409d31243cb4f3ffc96361e21a8490099c94ef0e735b3301f32394243f19b169e76363a66ec631099fd633ad195b305398988e243c95c6aa6a6361d01c85fd099cb6fb9a045b3337771524243f3d88ed4663639e40c253099ff00a115c5b307777bc3b243cb4cbab2a6361e2322f0e099c94d75d335b3301c10ad6243f199d30cb6363a65f483a099fd609e79c5b3053a33883243c95fb9f496361d02c8e57099cb6c190f35b333751991c243f3da7970d63639e66814a099ff024f2fe5b30774112bf243cb4f2b8586361e21b19d4099c94eecac45b3301f21509243f19b03a0f6363a66f575a099fd632f1655b3053991f6c243c95c7aeec6361d01d6463099cb6faa59c5b3337765023243f3d89ad4f63639e4194e0099ff00b2d9e5b3077761cd5243cb4ca291d6361e233dd42099c94d6cb4a5b3301c0e485243f199c8a626363a65e3201099fd608213d5b3053a270e4243c95fa97e66361d02d6a52099cb6c0e7655b3337504317243f3da6c8d163639e6744dc099ff02519985b3077409e1c243cb4f3fd706361e21a86ec099c94ef0d415b3301f32111243f19b16bad6363a66ec5ae099fd633af575b3053989a92243c95c6a9736361d01c87f0099cb6fb98ff5b33377717c0243f3d88eebc63639e40c194099ff00a12115b307777be34243cb4cba8d26361e2322d6e099c94d75fe2
def lower := 0x4000039ceee1e6029423995d24d9c6ddb1457ae4f6e63edff0baa052b6b4366e46256c865b08432f95968aa819afc55acc99ecf8afa7471de99e60b07701e057c39fe71ca3e0dd72cfbad6ae8b718ed63cb5dddedbb2b67aff94b0b1337938b1949375e9d29ccb2d2e1332add6253cce2dea9ab2c173a5ea81876eae3e604da524df624cdd17a5afd8a118986ec7c3f800b1dec0bf62a3443c06452203476fa87448c5350c49e6aea9ce6bb2c3f8bc32659a7871c2e32cb2ddbefe2dadc3fe1d0da0c41973126bdea975f30f075573257f3b6deffa8e6093d5fcc213764764dd3cbb791e72439a27ea0a47c6f9567de8e713fadad9e5b84a27b4ae3089ed710cb4d29597092e531b630916590ebce3d197ba93d4be257d8411b2e5eea7f504f448476d00341e69a37b72954a6c8b55d1d752b69181c68b7874bacfca56367cf4b0c9f698a600c68d0a86080c4b09346c923e43d376662c72e7d47149b6a0126520fa2053de8b7916b5febb49cc834be9ecb08dc5fc5f4ecbfc13465cdf876468b934746aeaf4f3364ec3a8da6728f072316520539bece1d8bfa186b53913d61e5bd809ce0654cfb56b83de83abcce428205466ff65e8b4b30b56fa0cb0dbef94983c7bc5b43029f87418e92d3803d474d8168858854a32fc7824a7e96811b8934732f5d80b72de86868fdb54a523aa0e039032bf964f6eb6f5e263a87f64f3927cf937e3023387d70f719983db19b8174fd666f9f5467b99a86b25f9fd2f547cb1641d992754ce686bb69a81ac0eff125696ec65d99421cd43609bb3097baea7df625fa800d7228643187a630dc3a1259ca5df52e14e5f257694030b8a67242cc8c9754e04c4a770ecc9233200dcc4d812745737bf8f39923aa30272e4afb5854e03391439508632908cf120231841819905d5a5cd77647686e6201fd7b3aa24733ef62eea77a92f96dd294f4c8d12aba05abf437b40fafc7c9e2f04056fafecf36f85c15fa08f613d2fa3cdb6feb2b5b60d5082b42c33fcd2b9aa325b73f6a03512f15ba152a279aac258faa54c03b48cde47244a1ce6d9aa4742ad8899434f267c78cb94a89d7288ec1be7b75c9094db7e01e27062a95af13301bb820d0a273ac776e3ea64cee4bd6e51608fa58c7334f2f0de22a3bbf413da250d3a9ea63a1c25a0eed93ca88609f73363bdb1f3c287654df7147778756bcb82028351dd4a5066c145d17ea3fd2ffa2082e1db8605de7f67f5abf797dbd69afd7c6b2fd7b6f6b861331472e31dd419aa62132011906886dffb17b6b2d0c4381471e60174c4e6e5ed82c5c40475c415160bbbbd531d29740f74ddb44270a089849bbc45b6adda901774b6a84fc790c51000ac06e410ca6a85767c540f4fb166a00d7e85c4f578bee20ae10172634b1aba7174a5388ac18e93cfd8e4d29503cd570dd37822ce3fc74355e0fb24f25be296ebf27fcfebcae119781021a3015bf9fc27f937e39e73181b9406dde905ad1690feb9289b58a2a3aef4ae01dc25efa1d93cd01bd0db80f2c36bb5105f6301953c6ae8b039616e20c7e578ba0e0e790d092a3a49a8c4f9ae3034d05ff6d4d0696a58a70eedcb9084abc91e85b13edd8e894f3a97fae799f327eb144df574f386128f951ff7a80bb8013e36c795767dc4ce38896e4a2dbbe5ab6574d374d9b8af17d6ee5a3af999682f77714e12dd6d9b84e5fccf228b3538f7cdbf1b43d3cb1853138e0008fe5285a0b9a3ad29bd42657f574666522207e877a00d40aa6d8a3548e5606ae8af50185af55050649106b3ec29161baf4162228eb9e75e87189c5a48421318cfe9a4121002911f345de7d5f355fec5fea42e5bd1b2e24232953e2c56a14d8e1918c70e9dd49a2c38a7874a48b8e4babf236615ab8ee4917f43f0d3e297a50c27c1d530df3ef7a6c9610af734f7cd5afabaf46a7bb5b8f323fd19b9d683f1c8dadedba90f1b70bd5204348c3d6ebbba836321cb89c57e2a1f680fb5a0fe6a0ecd9384a79ab19cb96685d37c21b99cd03b43ab062c82642a4157eb897c0ad5b12d41a4be2def63f0d37c9d3a278afc50caa13c36fcb6bc3d29e2f65f1d24e5113102efffa137e38b265d3135fb1a65adea0a419b97ec46327e0574591db33b0ef6629265fa8e66cebb46f9c9ef51ea5ef8edfa5aa395a67299695004f6c211b6016c439f420154498a9deb93873eb2dcfc35f9a519f0f56a86fd46e4cc666542249a48ab3962116b64c94555f65af48105e7833a643eeec21426f8d5b88be61c8708849d8ea7004e5b8d1564d02ec7f27e243cf6c6dc335932811a27307e015b9c9bfd37bdbcabcded8b09f968918587ecdb6fc3be03c27dd7c574ec983c367a6ed5fb745e4789d225387453392730d7bae4a3c83b808ef72997f71619c88def0e16df314a8b9c932fedec6a30d047f727f830920314ea8891d3ad841c1d7387a4b408f036086d0c3041c4f0f91eca48016b3abe68a086e12a013cb24f70e55c2a7a9c9602aed316b5a78b064180b69e9e0d7e32d4ea21b8fb45fbd06c7d16eb402303f607338907fa11fa07cbf76ebbe5c25a91ea7ba1d8f56d44f8906c5f89a375c62a7b32bb89ee1e7b335ed4fce1f89c63ddc74193f119ff8faf9d72db89089532026210387389e2a9678c21fe5aa35edb047ed6138fab6f663c4ce87d0c14408678aed9a713089ed45c337c15273bae31d02a27237aa6bf31a4464129901858c42214adf962339c6089db155184c53574f2a7ee620f5392a26663bad726a8672d0e9e9f39cb6d8550bb247bb7016bc4dbf43e8eab250d2dbf68d267c7d1db8187232dab82c5f4ee3694be4f4006952471ec5698a2704bf7d7a87702757aa910b2fd8bca1aea216d0bf69c5a662c080c62f8a2055229a991015fa25d7089842cbc7acafc9fc6bf1e8010fa7643f2f443a118e1b720b3c01d8e0632856667cb6c8cf4394f59229f21ad7b76e274ff2ae1ab7032d2671dbebfae780ca181e69b2c2ca701b523e79cb9b1d2034445b504f3597d29db06238b13cdce716e8355555fabbf3f7e018aa3cb0224d63d77718affd5cb52bbf53e7babf6beb4a8e5121c30f399f511e872970119d27802fef355a636f1cc7a04f5c70936d462c4e5c0d540257d8605922ab3ff4399087c4d6459954a32b00da593fe55328cd2d207f097a00dd714e41842bc82c518887a015774161fcb906ee21dfaa4ccb7683ac302a311f6424358aaf555ad7a9a45af9b8dc860f39d41ddd32cdb3a324a1ecf014564da2cb04b66b7e3b06f4bcac2a309fc3129e111dfd8f465e9b3c29631089fb50e9ff9818c1ed2ee3d09931ab2278ffcec115804e7e3c9b8f11392cb04d3cb29a5947e6b4385b84be0f229e54f2885f5fc9b064c6989282278592ce5f1ec20b0f157b4c45448621ab78accc3d2942fe816c7a1bafc86cb5fbeb6f2a5897706e3565d7155fbc4020bb417b5b88f99097c2643b47e3fd44a19812c5aa99aede975f0f27c9ba82b36deac4abed8912a3ff3504650cde9ba8ca7ec4b0383772873ecb7595357ea1011030a2100bc420181b1e1bdad9c4a276fd3676e103283c97fe21dc48b65c825ccc46828f82b711018e5d4716cd31637cd21540b2b606a609e3dc656c508187b
def track (b d : Bool) (q : Data) (k : Nat) :=
  32*((upper >>> (48*k))%2^48)+((lower >>> (5*(129*key b d q+k)))%32)
theorem aligned : ∀b d : Bool, ∀q : Data,
    track b d q 0=code b d q ∧ track b d q 128=code b d (advance b d q) := by
  decide +kernel

private theorem clocks0 : ∀b d : Bool, ∀k : Fin 128,
    roll (track b d 0 k.val) 96=track b d 0 (k.val+1) := by
  decide +kernel

private theorem clocks1 : ∀b d : Bool, ∀k : Fin 128,
    roll (track b d 1 k.val) 96=track b d 1 (k.val+1) := by
  decide +kernel

private theorem clocks2 : ∀b d : Bool, ∀k : Fin 128,
    roll (track b d 2 k.val) 96=track b d 2 (k.val+1) := by
  decide +kernel

private theorem clocks3 : ∀b d : Bool, ∀k : Fin 128,
    roll (track b d 3 k.val) 96=track b d 3 (k.val+1) := by
  decide +kernel

private theorem clocks4 : ∀b d : Bool, ∀k : Fin 128,
    roll (track b d 4 k.val) 96=track b d 4 (k.val+1) := by
  decide +kernel

private theorem clocks5 : ∀b d : Bool, ∀k : Fin 128,
    roll (track b d 5 k.val) 96=track b d 5 (k.val+1) := by
  decide +kernel

private theorem clocks6 : ∀b d : Bool, ∀k : Fin 128,
    roll (track b d 6 k.val) 96=track b d 6 (k.val+1) := by
  decide +kernel

private theorem clocks7 : ∀b d : Bool, ∀k : Fin 128,
    roll (track b d 7 k.val) 96=track b d 7 (k.val+1) := by
  decide +kernel

theorem clocks (b d : Bool) (q : Data) (k : Fin 128) :
    roll (track b d q k.val) 96=track b d q (k.val+1) := by
  rcases q with ⟨q,l⟩
  have r : q=0 ∨ q=1 ∨ q=2 ∨ q=3 ∨ q=4 ∨ q=5 ∨ q=6 ∨ q=7 := by omega
  rcases r with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact clocks0 b d k
  · exact clocks1 b d k
  · exact clocks2 b d k
  · exact clocks3 b d k
  · exact clocks4 b d k
  · exact clocks5 b d k
  · exact clocks6 b d k
  · exact clocks7 b d k

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Guard.Octet
