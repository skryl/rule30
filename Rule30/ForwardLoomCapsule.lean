import Rule30.ForwardLoomBeaconResult
import Rule30.WatchHeadCanalWitness

/-! A single input bit in a fixed board. The lower profile is
common. The two raw appendant bits occupy the next moving row. -/
namespace Rule30.ForwardLoom.Capsule
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry
open Canal (lay)
open Watched.Control.Seven.Edge.Sound.Port (West)

set_option exponentiation.threshold 16000
set_option maxRecDepth 16000

def seed := 0x8fab80dba58b0e0cf2dc1d5507b7b3afb391a8548f37f3eb42d4c38c334dba9de9fdddabce364bd2b4a96a54b5f3c0d190b16e361a199dcf7c58993ec4ea973f6ee5e4e5d6bc9cbf1dc1a9b32414f5e7e2177cfdab273ac71d261ca13744a9dbe1783bfacc41b9c61601081aa390c0399e7de819874f370a1d7f2b6dba2cd0c4cd271d1b69b4dba0af0e8e92ce31a71fc5c5dfc3160f6efab3f39c81aed0ef7a8ee420b32aebe3e80f31d6e1466beb3614f02826d3a9b3b420de6deaae7903ed45af3e08b9cba6b1ee31dffe2d59eb120a601e7111e58d6200190940915ff4e0da75c3847388dcc08ad7053657ef005543a5f242a60941374027f9a125b7ca75b478eb69cd3fa5339d0cdebc28071fed09e04fbff140d7ba71af83f73690da669cf13082a0d28be2c3365755ce04212b5f804088409268b84948d9ad81e0ac62d0a5ccf740df25192fb19899f5e8b405ca040b0d6e70251aae389d24308742edfb3cb38d0032bd23498e42e475785eec80e53d695556f87cf73d6e4d7ffa122bcc593b85e3fd0b19342ea54fc202b1f97e64d5ef0cb7acccad06f91c20fbef3671eb94c5da02ed23d3839fd292d3aa773c6965fd521e6f4a26b7c73617ef6682d7e7aa306f5e3c127f242bf6c7d82d325b643b046f32276d50115328c4869a0c1466dffe597ff3a80b0f48d8c4bd4cf0df079f5558ee6151c5a55711d35ec14115a9b5edef05c856bcc18ff683978737998308f1b97cd2101aa761bc1c69dc12fb6e7eca722db12196caf9ee2b65f10e166681428d0c1f0d2eb07e6bbddc4da25ef80e4fda4a08fdc46415970469c2a25187c6c34f9aa6227d299f8f7b553829d62c6afb2f68d524399f4ea7c7370439b03048b6e82ac6dc398bda33130a23b6c7019c45147e5eaae3e25b0e98b2170a2291d37f73ae4587b9c3e71825474af6ed92f9e23bfffd890e6e56cd79345e9de6f7056ccf552eba52c003252f04c2e3ccc5ee0c27c797d70de3b72e2a1ff244cbc5607a4211d69845f39d2976760e72f789c989cf086f3f6f38ce50e090e6b9ec98fc9d4713f683f2b4de09620f4ba18f9b88bc5968746ec367964b51329c
def data (v : Bool) := if v then seed else seed ^^^ 2^6259
def origin (n : Nat) : Int := 533*↑n
def board (n : Nat) (v : Bool) := lay (origin n) 0 (data v)
def base (n : Nat) := origin n+6228
def pin (n : Nat) := origin n+7093
def face (n : Nat) := pin n+21
def code := 0x12cfff713b
def medium (n : Nat) := lay (pin n) 4 code
def parent (n : Nat) := base n+32
def firstRule (n : Nat) := base n+36
def nextRule (n : Nat) := base n+37
def once := 0x1d0a8c148bcd993171e46255588909ca09cfaacd7d1d01c29665764d65d748ae42e0444a87353f85e97af2bd7941c615af99b23532b2ee47106cdefc26f2af1c1223c3f3c5287e781a462ae9dfe37143837310704a9f9ca69a5fb27b3d16fae48330c480a76e28e6b33039c2ab4f9604ee3842c2ec971d19b2501e9248b67596f75f9a5a92e9748b1a192d2fe735ab9a06c6c4065b311220a9c1ce7c2a259210ad23e719dea28342c11da52336ba829d337186c7a5cae9c967143a42aa38f84256ca1c31d8e78ba9a235a4003654e29bf1bb0239bba3cd537002f9f61fb4017314b9464ce9cdd4761da518dd3d02180d564bc1fe6bb1f63d160780eb3fc907b94968d292e75c0bddce59742866c09a0259e30f0801b61508b9aa0c411d2f94bbae71bd9c6b15ed83665d3d154730e73e940c0e1dce1ffad8cff7d4ea4c231a6b659bc77116141fdafe09aedee142d960c7b0e199523987daaa34de5fe59c9662409c79cd5805e85f57ed3e63e950cc227c13dc52f55520c8711c523f5000b3f6876cfc8cc340599afd662bd7067069a0f03bf54219790a777a58a0fa6710821d39a28f76c4b0625f45cc4e05efe5cab91c6af3c055f23a17b7a9069d330213ac65038ab58a143463f81fe6812684c65dfc93e498ea1df7925583b5ded6fcaeb1636ba4003cf001cac19917d4d6f8577194188e1554d23b35a6cbd51ba5d426363b4ae9424218c7cd28762d012c4f0c9d0eec59d1a8f075f382ab9328626ae463e0923827b9f649bf2f27a0e23693c1b9333bac366d5962195e29883a88446f4b7c20c13f04bfb1d046ebe34f18eae66b7dac86a6570eabb7785eee0d10955cc6e5366aa09e12d55fe4ee172b869d18e4e9858fd922c6a6a464ed84b5dbd9b74926982e6edb683c2aa3437c992ed9f319b76fa5d011ca3ecc88e6439ac7d697a1224fe0e37480004df93a3d2750fd6c2e43a118d277155e28bde6005fde18f6634776c23167868f051943491e36b201fef786d308be73a52ecec1ce5ef1393139e10de7ede719ca1c121cd73d931f93a8e27ed07e569bc12c41e97431f371178b2d0e8dd86cf2c96a26538f3f95bdee6

variable (n : Nat) (v : Bool)

theorem writer : board n v (parent n)=v := by
  rw [parent,base,board,show origin n+6228+32=origin n+1+↑(6259:Nat) by omega,Canal.upper]
  cases v <;> decide +kernel

theorem switch : flip (board n true) (parent n)=board n false := by
  rw [parent,base,board,show origin n+6228+32=origin n+1+↑(6259:Nat) by omega,
    Canal.complement]
  rfl

theorem fixed (i : Int) (l : i≠parent n) : board n true i=board n false i := by
  rw [←switch,Rotor.Front.Pair.Compass.Queue.Tower.Sentry.flip,Rotor.Front.Pair.Compass.Queue.Tower.trial,if_neg l]

theorem lower : Canal.Lower (board n v) (origin n) 0 := Canal.lower _ _ _

theorem entrance : Canal.Lower (board n v) 0 0 := by
  have h := Beacon.retreat (lower n v) (13*n)
  rw [show origin n-41*↑(13*n:Nat)=0 by unfold origin;omega] at h
  exact h.phase (by omega)

theorem upper : Rotor.Front.Pair.Compass.Queue.Fast.Top (board n v) (base n)
    (if v then 0x11f5701b74 else 0x10f5701b74) := by
  have h : data v>>>6227=(if v then 0x11f5701b74 else 0x10f5701b74) := by
    cases v <;> decide +kernel
  intro i
  rw [board,base,show origin n+6228+↑i=origin n+1+↑(6227+i:Nat) by omega,
    Canal.upper,←Nat.testBit_shiftRight,h]

theorem step : run (board n true) 1=lay (origin n) 1 once := by
  have h := Canal.inspected (ok:=fun _ r => r==once) (k:=1) (z:=seed) (t:=0)
    (by decide +kernel) (origin n)
  obtain ⟨_,z,a,e⟩ := h
  rw [show z=once from beq_iff_eq.mp a] at e
  exact e

end Rule30.ForwardLoom.Capsule
