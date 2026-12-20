import Rule30.HiddenFollowSevenMatrix
import Rule30.HiddenFollowPhaseTapOrbit

/-!
Four new instruction plates have equal widths and identical phase
behavior at rest. They cover every unary Boolean function on the
register. A plate precedes one further read in an ordinary command.
-/
namespace Rule30.HiddenFollow.Phase.Unary
open HiddenTile
open Plan.Packed (join)

inductive Op where
  | hold | invert | zero | one
  deriving DecidableEq

def Op.apply (a : Op) (d : Bool) := match a with
  | .hold => d
  | .invert => !d
  | .zero => false
  | .one => true

def plate : Op → Nat
  | .hold =>
    0x14c826d4f5892ef950e88aa42fd1650e6b0dbc648f74fa4d04b6a29af3112ef1a4efd5da4a126989b7266ee625fb46ca50a330987f01f63573047a79fe914b14762f69cf5f921a77eb39768f8720a3d89cc0d97fce289f331c3f62aca83b4c86bcddd56f49ba1bce30289e1dca6c8ec7ed15758cb07b4cb8ecc9d939ec38ba5f9c3923ed2dc171fb02f70bc8d17008ad1c7ed5f6f8785e6f1213ea082cae83c61e51ee614be1e220223602cb24775a0dcc1947395276f1cc9a10cc79021fae50738050c939ebb21608122ea2e91e4c28d8c349331bded20e361b7b5b84d7b7f866b8e232aa0ed116bba8d093bca7f018575195b6c9f4a928bccb868422e4ff22b6ca71151b3454e43d10bedd4d58fd1fec10588e6ce5780000cca45861236d379e29a14d06c1f2495f31ee8ccd71f6ccb592fe069ae1a28b62b93ae1feb65f8adfb299299e92bc08858f27bd20539cd4583967cf227d3a244ec73484248cbcc21ac095fc944719b14e8bf1067f5140cf61b9909e975ae0fe786eda5eacb29f1a90b94dc2c679142d187497e38cf8f5d1753b34f9231693d448b587584db52fdde827652b7eb39c6e808612cb7647376ecc10adef6dc32c0f8c03a92daee78e9f239de4dc9d65dd3486259cdb7cae6fcbfa656eb182bedcb6e912
  | .invert =>
    0x14c826d26c168274aea7a008959cf837abbdf3efae2b3f02f15aba285537f913dbb4a9c0f911858ceb6942fff06614049921af4e726830425ff11d1295ca4a387d91d8fda2aeb1960f69971d993b273d87174bf387247da5b82e3f605ee1791a2e0115a38fdabedf0f90baa26cd07f0186232b97ee63b2cbda756238c2f50f99f822d5311e01e0106e2b616a458146edc0fbeb1265f9bc1e8841eb03226bb0dd640bfda7ff7147ab086548307986df982c7645fe2c87a373cbdbcde199a71552fd7935762c7e4bf81770d3a4ce08b4328e6a0f3c0cabc8593f746b0797f97fb26bff2ee0bca8f6099228ee397b5787672a61f41e77a743d67bef515e47ef6bdf1860d245649106e5503e106274205d32cf2060ce190a52a689e7289f35fa99fe1e29a14d06c1f2495f053322dc3626ae23c4054a281670122b93346e4aca1ec2b99fba5714dfe20f592ddabe605b3d93a99486bfd1170bf58f92b6ea1dbbe21abf207e0e6f7e9b0c277e02cf87d6b563d9675d90a93584979758fac7e2f90eda90b94dc2c679142d187497e38cf8f5d1753b34f9231693d448b587584db52fdde827652b7eb39c6e808612cb7647376ecc10adef6dc32c0f8c03a92daee78e9f239de4dc9d65dd3486259cdb7cae6fcbfa656eb182bedcb6e912
  | .zero =>
    0x14c826d4f5892ef950e88aa42fd1650e6b0dbc648f74fa4d04b6a29af3112ef1a4efc9f9c4c9b1781cc9fe84bc8c634130c2330fab6303b4b4d04a824190f98ab7f17a23dfaf9e394e992a8cd26f7fccd66069ef35e275f8e7dbb9aca83b4c86bcddd56f49ba1bce30289d12002e15486840e541c5f5d1362188b7170ba50f99f822d5311e01e0106e2b6186250eb4664b53b1f8c73bc93a91cdee6a578ed9e7bc293fe55b30e7281066d273e76e456880cf260194fa5b8f4ffba8f3c98d229025bd35762c7e4bf81770d3a4ce08b4328e6a0f3c0cabc8593f746b0797f97fbe20d17a36e806e229fc89507619389f95def9500b7633029a1fd245649106d27eb572e693005f4eb43f254c6e6358fd1fec102cb03160421bf7c28ece4229dd47bf84ec00b591d104d9266b965b056eb7ec8e83944c3c4a47c712d3fb34eb3f8adfb299299e92bc0871f1e043db822d0536bc70f811631e72f599e803ae8f16161da07e0e6f7e9b0c277e02cf87d6b563d9675d90a93584979758fac7e2f90eda90b94dc2c679142d187497e38cf8f5d1753b34f9231693d448b587584db52fdde827652b7eb39c6e808612cb7647376ecc10adef6dc32c0f8c03a92daee78e9f239de4dc9d65dd3486259cdb7cae6fcbfa656eb182bedcb6e912
  | .one =>
    0x14c826d4f5892ef950e88aa42fd1650e6b0dbc648f74fa4d04b6a29af3112ef1a4efc9f9c4c9b1781cc9fe84bc8c634130c2330fab6303b4b4d04a824190f98ab7a7588182cb75e8f023b49e784b95374d661590ee0c7655dba3023038a36932cb7d9296bbf95c9a0d69c87fcafa7423abd0d24e38866fc03d49d939ec38ba5f9c3923ed2dc171fb02fd0f123261db92e76a2e51de629321a7791886e26bb0dd640bfda7ff7147ab086548307986df982c7645fe2c87a373cbdbcde199a71552fd7935762c7e4bf81770d3a4ce08b4328e6a0f3c0cabc8593f746b0797f97fbe20d17a36e806e229fc89507619389f95def9500b7633029a1fd245649106d27eb572e693005f4eb43f254c6e6358fd1fec102cb03160421bf7c28ece4229dd47bf84ec00b591d104d9266b965b056eb7ed13634c18243a4bf4cf8e6d8407a3e1b9c6f965f86a5bd0e4cdc6027490c912ef8f4bf4c658f2f4571603be9ce18a15108384146d3830c369516d9aba01f78912f5cc21f7599ae525ecc0031879bbec5b6153a18bea23122dcdf3aec09ed6e410747250acd093d448b587584db52fdde827652b7eb39c6e808612cb7647376ecc10adef6dc32c0f8c03a92daee78e9f239de4dc9d65dd3486259cdb7cae6fcbfa656eb182bedcb6e912

def layer (a : Op) : Nat → Nat
  | 0 => plate a
  | t+1 => tick (2^3789*pair t+layer a t)%2^3789

def body (a : Op) (p : Nat) := layer a (p%34)
def seed (a : Op) (d : Bool) := join 1 3789 (body a (Tap.out d).phase) (Tap.out d).code

def dest (a : Op) (d : Bool) :=
  if a=.one then State.low else if a.apply d then State.base else State.high

def duration (a : Op) (d : Bool) :=
  2837+34*d.toNat+(dest a d).phase-(Tap.out d).phase

def accepts (a : Op) (d : Bool) (token : Nat) :=
  clear (duration a d) ((Tap.out d).phase+19) (seed a d) &&
    Seven.check (dest a d).width (dest a d).code (duration a d)
      (3789+(Tap.out d).width) (seed a d) 0xffffffffffffffffffffffffffffffff token

theorem duration_ok (a : Op) (d : Bool) :
    ((Tap.out d).phase+19+duration a d)%34=(dest a d).phase%34 ∧
    Tap.delay d+(duration a d+(Tap.start (dest a d)+1))=3742 ∧
    Tap.value (dest a d)=a.apply d := by cases a <;> cases d <;> decide

end Rule30.HiddenFollow.Phase.Unary
