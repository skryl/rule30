import Rule30.LampStopBorrowToggleContactOctetCells

/-!
A single packed check of all 128 possible registers. Each lane has
55 data bits plus two guard bits. A fresh copy of the clock pair
is placed in each lane before applying Rule 30 in parallel.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Guard.Octet.Wide
open Packet (Has agree)
open Weighted (chunk)
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 8200

abbrev Acc := Fin 4

inductive Op where
  | hold | high | both | dec | inc | low | neg
deriving DecidableEq

def command (b d : Bool) (q : Data) : Op :=
  let a : List Op :=
    if b then
      if d then [.high,.both,.dec,.both,.hold,.high,.dec,.high]
      else [.neg,.inc,.high,.inc,.dec,.dec,.both,.dec]
    else
      if d then [.dec,.hold,.hold,.low,.inc,.both,.high,.high]
      else [.high,.both,.dec,.hold,.both,.low,.neg,.hold]
  a[q.val]?.getD .hold

def act (o : Op) (s : Acc) : Acc :=
  match o with
  | .hold => s
  | .high => s+2
  | .both => ⟨3-s.val,by omega⟩
  | .dec => s+3
  | .inc => s+1
  | .low => ⟨(s.val ^^^ 1)%4,by omega⟩
  | .neg => ⟨(4-s.val)%4,by omega⟩

def execute (b d : Bool) (q : Data) (s : Acc) := act (command b d q) s
def address (b d : Bool) (q : Data) (s : Acc) :=
  64*b.toNat+32*d.toNat+4*q.val+s.val
def code (b d : Bool) (q : Data) (s : Acc) := 4*Octet.code b d q+
  ((0xc9c9639c9c9c63c9369cd8d83636d8279c9c3636c96363c9276363278d9cc98d >>> (2*address b d q s))%4)
def output (b d : Bool) (q : Data) (s : Acc) :=
  4*Octet.output b d q+2*(s.val%2)+s.val/2
def stock (b d : Bool) (q : Data) (s : Acc) (l v : Bool) :=
  Plan.Packed.join 1 55 (code b d q s) (Parity.phase l v)

theorem receive : ∀b d l v : Bool,∀q : Data,∀s : Acc,
    let u := chunk 71 (stock b d q s l v) 14
    7≤u.1 ∧ agree 7 u.2 (output (Stride.output b l v) d q s)=true := by decide +kernel

-- Each lane reuses the five-wire trajectory. The additional table
-- records the two accumulator bits only, once per 96-tick interval.
def lower := 0xfbbb890004af64477ff45db4ff16dea6ebce7fd4414a490aeee4b3187f83106ec4541dbafbd432bb2043bcd6c13e1c164159711afae979bd4543d33cf51b6ff54aeeedc5551fa31122aa108e1aa438bf3be9b2a81141f1c5fbbb1e64d2ad6453b910148efae8167ee7516e983946b4943140c244fafbc2ce810168669a04e3aa01bb22d630607d9964d6e6f308b3bbccc5c9ebdf79469cc81e54474d16fa87a6cdc0721f67e2f4d9b3df174229d304598b9c955d70fb4cdcb82fba3dfb045a570ccee7783653528cc3183b3a65de6ee99909cbe8a2c13c99d4b01121843afd2f39895274a32b7a18ce68a42177c86510cdec9c00825ae1989ed7aef68ae510f02599abafbbf673d33193572b7fb9dd2614bfc9d8746b62d514c4e0aec1f21358e01b54451457734b769b7e20610089b77f804888a2a5661fff9e97c04a976b3983a82fefaeea3268664c6027e2aec887341ea9c8d213e37804191b5fb94a7460db54e01104102261e23ce2b753455dce22ad51dddf7f0334aaacbc2951fc23e6cd6fd7c13f72929f6f1f894a2ced0fa7599a0d033ec24d2701603ebc7359734eecbd458bb0221b0c256c58e834c5fc062ccc69fe754f79a36eb7e151f33cb2290491ef9946a27c7ca3a4adc1f79b85af20ccf58566b97187254356be9260c261bb9e810dee5774e5970390dbd6190a95379993cab201a2cf63be2b404a669e77c51c4bac7c6b10700749bf1d32ea5c5202a241993a0fa20de62e0a5aa226cdec044a2e71a5a03be6fb2d846db3043caf7e533bd9b529066c9330696956734c81ebe920729293e4525521cea4867bf090757f714cc6f5af758b37b5f0ff77398b9511f7b24f0f56eb3ae78d138e65169fa2b066e8ce07c5339c6653c3c032619d4bebc7527c9f01e942cf216ebdf29885914cb5252ab64ed1ae71afea40d3959ce7f615980b897ad0bb4923e4459608df8facc7e3f0437c1ec53680142f8e4e8987477ed8bd5ca54bc179a743be8a7cdd0c419e0707fe31b84fb24fabf1586c0c9b2a340cd5edc2f85ee1c76b110c35d8adaf992b6a516294b9063d5417adb1bdcd2122b8de802c7f62926420fec85f753b0b75839bd1091cf8b3d0e50680ec38aa4638808f4075b1220e76b7854dbc37f02c239e1c5bf8b981934a93fb0f94e5d07a61cf987ee792a37c73175ab9d0a206e5e20d6ce845c49ade685b053d5b96dff136dd5da1520e4775b23e2d018e962a57976cb490eadecd4c61fc6ae5ac1b0852f349acd2bbf10c1da13072a9113e12dfd3491376f27cdbc8de403343343fe1c9c6573f9797c7bcf9d7e7e201fef53b494b3dbe7756218c0ddd7aa23f23f117989f6f705b5b0a45948f46527fc446b478a861c4623a7298e9d8b156616616ab49c93026ac2c292e9ac82b2b754aba06e1c1e68eb220374d958882ff76a76a442cdca3a250e0e5b8c674f7e6b394ef61f966e52340ae7080c306f899a8ed7598d39e0bb474c68215cb278602421ad432d1a342f66b9476ca8e6b448c8595e38cdf1d6857e39e1e3ed9321a2b3e6c1ba34ac33b07615fb25d59653adccfdb820cd86cb5ee12193d7409e72d357174f816784f617a33ec1239fdb3e11d9d0c0b6d98a483d02b6cb4b68327a376cd44283da11efdf13e592c772f037da86f4106479546a131343515b49f73026208aff4e493b840c3e528f5b3243b3585e16bbb2f4fef52a3e3a7bed6dd672f62398117d68f44ba8a46b0c79227a5628fd3a145312c013f464616040e1ca2657375dfaa1b1c6ed1596b07da0e6716e60d0b43eee7a1aba07f6b6f2eb838cdfab8c97d83d0f674c485e7b4bcc07ee4be1795bb6666e2991b847f19de7b8cd9c5448ce49b0fd2769f9b8206c48bb047902b1ac572330348e94bb12cc87448d98afed9c28d685a32191d0b2e1e9952bb1eb42c0ee3333b7cc4ed12a4c8b2ed98c9011d9b1ce5a8723caced75391dee512c57e4f902766561dbc1ee4799d211d85502db9d352c665328d81a21fee7ec8e8c47eaac3d530524d1a93e439a0c33d8eaea5d59f2f5a67a348dac369042108849ea1055e0ff6ff38fc5e47a5d38a219d00578ec8607933067d8d4f74abb2b9dbd912bff96806507184fc6b16cf59668dbfbf080ca7a0f32f61d8f963c51745dd1cbf4500b5aa3aa6da90b12f086df74c833ba0f002da0d57d2ab07281d03803d508578ecd136ee09e67b2a300b12ad8853714397bf086cab0a003e65bcab5bf1fa8ab4949ee3416997307522a96b4199ff66ef5a5578f580287fe527d4856d56805d02db98463bb5cb32e7f655e47f8dd062416c2ea5d39fe5f556b30e9fe0ea4afdfe1c1cbb6143cc2652077fc3e14ccaa504291281553ff926dc96004247508a9a34d8979ca6bc10c1acddd84ec9ae0902baa4ef5beaa010f608da7bea3a3fc84872888b188210afdac0d8d8e958c439ff0517c47d4006aac7389c355171205dfcf618dc2c9f3e94594f9888d1b9cfb5c57eff1ba0ebff545a35d8f2ebf6f6a9d1d27ddde4dd745fa8f958d8dbc0d916caa12c6977fb2d4c4216e9d809306d069cb386e8ae430b42e5c366ee821499165daee0a4f61574ecae7b009dadf2a5fa1dd30a40c46a786a12ce33410a6b8dbb3dd54793c22ae78191743bc8d5c653853c9e6d3bdfb165e17b09633bbd741cc4308fbb5f1a34021b9fb2e55c8f8a7f0af48865f15913f2d3f479b66145f3ed8ee68808723bcc2b92bf1e8f11ec6c5b19f895415094f7dd938c22f4f7313e247e397b81e62048e11f44394c2fc1b0f839c09feefb9b92199e59e3168736f122a434b01ed276e997ec7ea4bda44b9390e4cadc01405c1a288c6d977a1a2646b712b6c2ed4b3751db44a116c197a94e5ad6c95cabbaecec74ccb0cb643d263a477f161e54b033251b482f0e8bfa33e924ab8036ff9da9e38e3996a570bb38f423f092e6d9abf762f93db13c49002255e7845ee3440dc1824d65da53b3843497a6528e065dd1566704e1d7a5bdeaf66bc71fed563aac8fcb6db6cc3f025ee6da176a5c7b38cfea237ac68e4691c557700b2d10bb6115894d718308f06e6d161c2f307db530884e13f6a1d6703edf7c929f4c9f81e21aca75afc82e6e896332f9ae6bb4f13782487e02428e26a40830db593c8d0bc7390c22850ca4214db27710852142d6f20b69b46a3f483256b8a29c7ca19cad4b74f9f20fa9d7b3bdc3667acfb3ee1a462d71d2b5717db73f15d658e0c69d85e926c5977d059f17418e72245d0741783a75e3c682973be36ff0acb2f0cfe20d4bfcd8d3172ed7a0bc204380676878104e5b87224a5e61426553d196028d1228fc10c98e2e254f53c4e2ee1fa234b4aef8785a233d7c26eb63aa5f9e7a59ab7581ea98d86427b82f5e97516d5323d2d451b0ed2771f0b3417300684c357d8477da9459cdb7b701a0691b7bb4af761e1fbad2d0f766fb5544cdcfc65aaecd7e51798a6ee93829ff421a6a28b66e7d24db5042e20823406fbbd9885e685018e16fe0987015a1e5953b383130d66425b39d6bee573db73ae0011989a930ffb982b042cdf3bbc6d7caa174f3f7de33b28718e0517b75d76153aee8cdd0b3d054db43ab5cd2540f4b0c06e6d6465833170e6c83ebb0268e2cda058d2d8f506a7a4098f25daff5e2b9c62047911445a4644c0fba4f61b9933ccd2adca4d92bf1603e899239d5138344da72bf0ffaeb86b3e9a9403d72d18f7498f50d878da053f2f15cda708faa0b7ec937512c44110f131195aef1a34ecc669987f89f18c7ea4356bdcc76c8046d6118f27ea5aafbed3e6bcfc15682784da2160f481f88996df6c2951279ac4d9b60009e0e14d509da416f71b5a444b25827e6792ded199cf0c25f5aba71c1f8d967be986d7b9af8997ae07283d2bec629e20235a1d4addcc38a397c0472cf918ce3555cb5b41805c8f143a24e0f111e70d72b32c78b84cc9a5970a0fef2494ad8c32ebcd382ecfadcc2fb527d687eb937cb757b6ef7b9938fff5862d3ef21fb257b90f668fd4e193ad5c61a03d3e5efa855ccf5314641de5d502ca20a4522d567b11b8771d1a93da55f8f793b1a53d101fbc8d6e3ba2ecc6daaa0d3786ba74ae702ec5a33da81b4c6f80934f5686b0bafd0099a06413148b080579f75f10778032e44ed22484fc68f00ada2c6e4f068454ae9d83fa3fffbd672c573418ee7215a0756d2a3c25a9ff4197ec172e47b14f05589fd9d1645141f671ea22bc80733e87b3e1b471f7c4c43ade54ba303e46e83eb8dc0d8af6aaae8327902614dbb2740f520387f6970fcaa14c2b9427b12e41a500dca8c84310414a324bf77e9d5266bd2e6b4e124a291916f8b01ef656b13bd6bed8958d78ef56b0aed45b02d6d7b1dba96f1cf8055a0b424f70d9b283e94a6fb127734724807e06d55fec7f5a4a079804a52984bae9686f3872c9961e41fc6107f7327a62dba03e5fb810e578382e48efc3a49ad500f5e171a258ce7d6bc1f3ae472261271d52b53800ab92a0f1f52cd51f07cd1efbc3d3a6d279cc34b14a93452a2672f33aa27f5f377df56567336e317487f9c75e0406013b178c6ecb649d19bc5b2302650220392370c3b2e3737132b38a01ca392bae7ef43b0cf5082789e890bc637f66ff72a0a6228a03032663b6421d2ac920b5153546e42d93b9e31c84ce90e76573057756c762596e7b6262467e6df549f6c7efb2ba16e59a05d72dcbdc5e9362a3ba3732dccbc83c6938271916b705095b0c6e06633c5077543657de60748054d74076334dc908a1e4b5a26cbe476ae9fc29f07b3734aeb66fb26f4c77e7debbce2ef6267899e9d693c6d724c43e2505c0e593b53366905220163028b3521d50182152366189c5df4b1e0f739eb123fbca97ca52e6261fbe33ae73a1922b28bee9b750dafd85a1a329ad2f6d4898b815d51a24d9fa14e548b08f15ee465b97aaafe23a8d05dbc78265c4e175ac8cd4ee9ead27c9c57fc7ecc78c6b912b6c4e5050566058fa8d0f4f67cf87a381dcded40804f718caf41b01de5da40bb130ec2fffab76fd8508e92d73091b420f9d981bbcbf8729c902a92b992d93ec47e391b0505033fbdb65aac53be1f55467054eaeb52f70437d8811ef6a632fa4b9183bd607d8c1844d72c04fa402c2bae62abd4553a566ab6088bbd07467315795e8f41e3f189bcae8e30ff906eb4a00132501bfbe07a251628dd44ba3f367af1ec4d6e83528d94d11827951af15797efb37fe81006f033fe35ddee8521326402c0bda14b6a4dce94974047856a938eeed27af37929897da5adb1efc0efce6757c0461c6cec268ddb9f7bef0fb05f0d001f641730a0dda4d781c6841b941d673e5ffb6df4c1a318891c21512d03fc6dbbb872fa62c7cdc28f0f8e4ba95ba9b320295134939b973d88eca2eba5ae50a58554a314265f588f182d493d14ec148326b0aae38a194f64ddc6d074586a166d2dfaed7ecc2f0db6ec21f1dc431c84e888c14469c3513b1be50f5ba2e9b53a31a49101e51cb569d701a6d2c8ba389a90999baeb1ce2be12c16fc385210d3f433878afb82b997a58e3b974a4891649d1bddd94113c96046e4eb05a0ef7bce06f64f1c454b049e03c8254f3879def6dcfc5cccefbe49b7eb47943a9624882a3c127b432f46d9ddf0b1aaa466407b6f9d0f2dfd5a7cbafc1e077b428b6299a125fa342a317b599dd382d417a37fe56448a825c5ac718510ad3a716a4c371dd7f69472e167a138c88a5e4fff133152e3ac85a78a80f29efa94b522e17de37ccf470af617f642e0cc886d78142f62ab0311dfd7090f924d045f86f243f19
def track (k i : Nat) :=
  4*Octet.track (i.testBit 6) (i.testBit 5) ⟨(i/4)%8,by omega⟩ k+
  ((lower >>> (2*(129*i+k)))%4)

theorem aligned : ∀b d : Bool, ∀q : Data, ∀s : Acc,
    let r := address b d q s
    r<128 ∧ track 0 r=code b d q s ∧
    track 128 r=code b d (advance b d q) (execute b d q s) := by decide +kernel

def pack (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => pack f n ||| ((f n % 2^57) <<< (57*n))
def mask := pack (fun _ => 2^55-1) 128
def feed (w c : Nat) := (w &&& mask) ||| pack (fun _ => c <<< 55) 128
def step (w c : Nat) :=
  let z := feed w c
  (z ^^^ ((z >>> 1) ||| (z >>> 2))) &&& mask
def roll (w : Nat) : Nat → Nat
  | 0 => w
  | t+1 => step (roll w t) (clock (6+t))
def block (k : Nat) := pack (track k) 128

private theorem stage0 : ∀k : Fin 16,
    roll (block (0+k.val)) 96=block (0+k.val+1) := by
  decide +kernel

private theorem stage1 : ∀k : Fin 16,
    roll (block (16+k.val)) 96=block (16+k.val+1) := by
  decide +kernel

private theorem stage2 : ∀k : Fin 16,
    roll (block (32+k.val)) 96=block (32+k.val+1) := by
  decide +kernel

private theorem stage3 : ∀k : Fin 16,
    roll (block (48+k.val)) 96=block (48+k.val+1) := by
  decide +kernel

private theorem stage4 : ∀k : Fin 16,
    roll (block (64+k.val)) 96=block (64+k.val+1) := by
  decide +kernel

private theorem stage5 : ∀k : Fin 16,
    roll (block (80+k.val)) 96=block (80+k.val+1) := by
  decide +kernel

private theorem stage6 : ∀k : Fin 16,
    roll (block (96+k.val)) 96=block (96+k.val+1) := by
  decide +kernel

private theorem stage7 : ∀k : Fin 16,
    roll (block (112+k.val)) 96=block (112+k.val+1) := by
  decide +kernel

theorem clocks (k : Fin 128) : roll (block k.val) 96=block (k.val+1) := by
  by_cases e0 : k.val<16
  · have g := stage0 ⟨k.val-0,by omega⟩
    dsimp only at g
    rwa [show 0+(k.val-0)=k.val by omega] at g
  by_cases e1 : k.val<32
  · have g := stage1 ⟨k.val-16,by omega⟩
    dsimp only at g
    rwa [show 16+(k.val-16)=k.val by omega] at g
  by_cases e2 : k.val<48
  · have g := stage2 ⟨k.val-32,by omega⟩
    dsimp only at g
    rwa [show 32+(k.val-32)=k.val by omega] at g
  by_cases e3 : k.val<64
  · have g := stage3 ⟨k.val-48,by omega⟩
    dsimp only at g
    rwa [show 48+(k.val-48)=k.val by omega] at g
  by_cases e4 : k.val<80
  · have g := stage4 ⟨k.val-64,by omega⟩
    dsimp only at g
    rwa [show 64+(k.val-64)=k.val by omega] at g
  by_cases e5 : k.val<96
  · have g := stage5 ⟨k.val-80,by omega⟩
    dsimp only at g
    rwa [show 80+(k.val-80)=k.val by omega] at g
  by_cases e6 : k.val<112
  · have g := stage6 ⟨k.val-96,by omega⟩
    dsimp only at g
    rwa [show 96+(k.val-96)=k.val by omega] at g
  have g := stage7 ⟨k.val-112,by omega⟩
  dsimp only at g
  rwa [show 112+(k.val-112)=k.val by omega] at g

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Guard.Octet.Wide
