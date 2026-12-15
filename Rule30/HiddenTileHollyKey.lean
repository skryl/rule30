import Rule30.HiddenTileHollyPhase

/-! Every ordered merge and every transposition on eight states
has one and the same physical cost. The three raw coordinate
bits are the ordinary binary expansion of the state. -/
namespace Rule30.HiddenTile.Holly
open Recurrent (frame)

abbrev Value := Fin 8
abbrev Map := Value → Value

def entry (i : Value) : Phase := [3,6,4,7,2,8,1,5][i.val]!
def Packet (x y : Row) (i : Value) := Held x y (entry i)
def mix (a b : Value) (collapse : Bool) : Map := fun i =>
  if i=a then b else if i=b ∧ !collapse then a else i

def decode : Nat → Nat → Code
  | 0,_ => []
  | k+1,n => if n=1 then [] else ⟨n%3,Nat.mod_lt _ (by decide)⟩::decode k (n/3)

def table : List Nat := [
  0x1e17714377bd22c773c0a7d1f2317f1c9a68069b,0x5f1aaea8fc0397016dd5d32f3ca91350eb30c3,0x2da861b6b51c94b0ec6f9cad,0x1723ecaf7ceb065b9ca7519143b7d,0x2da861b618cedabddbf600ad,0x492286e8427dcff6fe2ad67970f,0x2da861b72dc4324bf6286511,0x2da861b1064920b32bb4f0ad,
  0x5f1aaea8fc0397016dd5d32f3ca91350eb30c3,0x1e17714377bd22c773c0a7d1f2317f1c9a68069b,0x2da861b6c19a50953bcc71e3,0x2da861b76a53568c98689132,0x2da861b7632d4696c8203801,0x2da861b751d16cf8d6772e87,0x1723ecaf7ceb065dfda22c0d06cb9,0x2da861b6a9169951b138e717,
  0x2da861b6b51c94b0ec6f9cad,0x2da861b6c19a50953bcc71e3,0x1e17714377bd22c773c0a7d1f2317f1c9a68069b,0x904d0ee807607e96b64fba,0x904d0ee807607f7671d454,0x2da861b6c194380dd16a3cd9,0xe7246eb00e297b89779ffaeab,0x1723ecaf7ceb065b9d7ce0f2391d3,
  0x1723ecaf7ceb065b9ca7519143b7d,0x2da861b76a53568c98689132,0x904d0ee807607e96b64fba,0x1e17714377bd22c773c0a7d1f2317f1c9a68069b,0x1723ecaf7cff0b047ae6957de843f,0x512b586280294607fdc94e1,0x2dadee2c68ab2c23762bb8eb,0x904d0ee807607d0714254e,
  0x2da861b618cedabddbf600ad,0x2da861b7632d4696c8203801,0x904d0ee807607f7671d454,0x1723ecaf7cff0b047ae6957de843f,0x1e17714377bd22c773c0a7d1f2317f1c9a68069b,0x904d0ee807607d06f582dc,0x1723ecaf7ceb065f45529f472339b,0x2da861b76415b5ac3f093d25,
  0x492286e8427dcff6fe2ad67970f,0x2da861b751d16cf8d6772e87,0x2da861b6c194380dd16a3cd9,0x512b586280294607fdc94e1,0x904d0ee807607d06f582dc,0x1e17714377bd22c773c0a7d1f2317f1c9a68069b,0x904d0ee807607e96c085e0,0x904d0ee807607f7336b24e,
  0x2da861b72dc4324bf6286511,0x1723ecaf7ceb065dfda22c0d06cb9,0xe7246eb00e297b89779ffaeab,0x2dadee2c68ab2c23762bb8eb,0x1723ecaf7ceb065f45529f472339b,0x904d0ee807607e96c085e0,0x1e17714377bd22c773c0a7d1f2317f1c9a68069b,0x1723ecaf7ceb063b6d986081a8c37,
  0x2da861b1064920b32bb4f0ad,0x2da861b6a9169951b138e717,0x1723ecaf7ceb065b9d7ce0f2391d3,0x904d0ee807607d0714254e,0x2da861b76415b5ac3f093d25,0x904d0ee807607f7336b24e,0x1723ecaf7ceb063b6d986081a8c37,0x1e17714377bd22c773c0a7d1f2317f1c9a68069b,
  0x1e17714377bd22c773c0a7d1f2317f1c9a68069b,0x5f1aaea8fc0397016dd5d32f3ca9182fe3d077,0x19b1662f9d18a3c41a06cc7a2,0x19aeb6ed25b82a449205ff118,0xe736d0488449c8d34665bd6f1,0x19b0c17f57ca2108b6c106fa0,0x19b1d1f25e9d5904590447dbc,0x19aeb6f7284c363098683f81e,
  0x5f1aaea8fc0397016dd5d32f3ca91352a14143,0x1e17714377bd22c773c0a7d1f2317f1c9a68069b,0x82047e415cd7c87d421fa3546a,0xe74060ce1e1061ef35944b041,0xe736cd8c3992c441ed9e53c0c,0x19b0c1828cc20fed699641df9,0x82048366e020fb76d0e235906c,0x82047e416ca89d063f362ec198,
  0x820ed4c372d2d0fbd07fe9c660,0x19aeb6f72baec84c061434c2e,0x1e17714377bd22c773c0a7d1f2317f1c9a68069b,0xe7246eb00e307798f405d54e5,0x19aeb6f66dfdd194f3a7f6521,0x19aeb6ece672c387a787554c7,0x82047e3bb98e32287afce6bdac,0x19b1d1fc00934e2dcf298d640,
  0xd043522b655bbaf695d06ab0ed416,0x19aeb6f71de20b56f0108158b,0x19aeb6ecc6edef8b55b17fed2,0x1e17714377bd22c773c0a7d1f2317f1c9a68069b,0xd043522b64fab943ff9707b6b41be,0xd043522b6558440ba2bc14ded8edc,0x82047e30e376df5158bd2c7c50,0x19aeb6f393de4d402ff00d291,
  0xd043522b6443380b53beba2365f64,0xd043522b64fad8865aea6266572f6,0x19aeb6f3889954c6b9cf12e0d,0x19b0c1db66e7127d2f95154d9,0x1e17714377bd22c773c0a7d1f2317f1c9a68069b,0x19aeb6f393c938a0d9fc88181,0x19aeb6f66b85f1952e523983b,0x19aeb6f6bf1a55a557a412d58,
  0x82047ea6b3c3b1d55453068579,0x82047e416d575c655218f920ea,0xd043522b65517825fb2f545e21e2e,0xd043522b6551d6f7b070b91e5415e,0xd043522b6443394deab38c752ec0e,0x1e17714377bd22c773c0a7d1f2317f1c9a68069b,0x19aeb6f5b775f07fc2b9fc07d,0x19aeb6ecc6ecb37c6209376ed,
  0x51352f778f49e9b9299df1a,0x19b1d508c045114d976d96ee2,0x19aeb6f6aacb7cb0eeae5174e,0x82047e416d4b1844c469c94c69,0x820ec428a0a27fa97316d99625,0x51347e8200f522e55728f95,0x1e17714377bd22c773c0a7d1f2317f1c9a68069b,0x19aeb6f5b00e508072b8c57f7,
  0x82047e3076b7d78a95796956da,0x821416633a3b88a94f20dad330,0x19aeb6f37da76d423fec6972b,0x5135319adf905ac2c3097e8,0xe7246ea37326478db33d8b97e,0xe7246e8f0c5785993bc408885,0xe7407dabcc474c38dcacc1ce8,0x1e17714377bd22c773c0a7d1f2317f1c9a68069b]

def key (a b : Value) (c : Bool) := decode 99 table[64*c.toNat+8*a.val+b.val]!

variable {x y : Row} {i : Value}

theorem Packet.cells (g : Packet x y i) :
    x 4=i.val.testBit 2 ∧ x 6=i.val.testBit 1 ∧ x 7=i.val.testBit 0 := by
  have l : 7<width (entry i) := (by decide : ∀i : Value,7<width (entry i)) i
  have a := g.word 4 (by omega)
  have b := g.word 6 (by omega)
  have c := g.word 7 l
  change _=x 4 at a
  change _=x 6 at b
  change _=x 7 at c
  rw [←a,←b,←c]
  exact (by decide : ∀v : Value,(data (entry v)).testBit 4=v.val.testBit 2 ∧
    (data (entry v)).testBit 6=v.val.testBit 1 ∧ (data (entry v)).testBit 7=v.val.testBit 0) i

set_option maxRecDepth 15000
set_option maxHeartbeats 75000000

theorem key.cost (a b : Value) (c : Bool) : Holly.cost (key a b c)=99 := by
  decide +revert +kernel

theorem key.act (a b : Value) (c : Bool) (i : Value) :
    apply (key a b c) (entry i)=entry (mix a b c i) := by
  decide +revert +kernel

theorem Packet.keyed (a b : Value) (c : Bool) (g : Packet x (load (key a b c) y) i) :
    Packet (frame x 99) y (mix a b c i) := by
  have h := Held.step g
  rw [key.cost,key.act] at h
  exact h

end Rule30.HiddenTile.Holly
