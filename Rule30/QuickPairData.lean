import Rule30.QuickSequence
import Rule30.QuickProgram

/-!
All pairs of two-input Boolean functions, selected independently.
The first transfer delivers b. After a NAND, transfer numbers 12 and
13 deliver g and h, even if the first capture is replaced with v.
-/
namespace Rule30.Quick.Return.Pair

/-- One row per h. Read a 24-bit field at offset 24g. -/
def codes (h : Fin 16) : Nat :=
  match h.val with
  | 0 => 0x0013d4021975076ce60913801d2eaf008d90073c272295af013078008a9f3a080945899f1cb290112be27a48374ef5d0
  | 1 => 0x00ebfd00e50701234a047fc503f58c01283c0fb14f12a5b201e1680908401cc4e01fa73a3d869403b61777f8914abb0a
  | 2 => 0x00e49f00f084011e22013283007dab09f4af03a81b01d3ff00fc4a03cdfd075e5f070700023eb807d1980fbac900fdb3
  | 3 => 0x00465a0039e2008b6d00e16304dae411a29c027f20011be7001efa0070b20275c003d77b0ea0de048532088e5d08ec3e
  | 4 => 0x01ff750078270835c903ce9e012f5603f6f901f2d613be6e026c25126d500211200982c608b97309f8390e2fe74cbedb
  | 5 => 0x01c39802135301f9fb00944700e88c0436ec007768025bab0965b9021157093f2a1db85204a376026cf3075547074873
  | 6 => 0x0071a8000fd8000f1d000f67013d0c02161b00f743008e0b00240301cfbc04d725111ff90039be0089ab01c9470900f2
  | 7 => 0x0098e3007aa30084a1000fff010f6d0269a901c77700392701094800107501dbc6007d670214c607630204e1280090a0
  | 8 => 0x00498f00f657007dac0009770208960381db04ffa6089cab009e9600e4b40230890ead620267ae07bfb001eda74aea9e
  | 9 => 0x001ec20011e800082109c251008b8b0f266e12390809d31100975f004d540047260e802103801c0464f80f365d038faf
  | 10 => 0x001fbf01eeff00f44700783001f0230e3f020275df02062500eb56047ecc00474104e7b1039c4f03c59e0f8af90847b3
  | 11 => 0x007e47000fce00e5270041bc0043b60268d4012f520075ab0020b90012c200809f0046260023ca07391f08ab0403e969
  | 12 => 0x00e7f4013f8702658c09bd480023070492f10101921ff1de00933800812e00e35901072000229607ee770083cd13f756
  | 13 => 0x00827c00709100e6a1043411012e1300ecbd003bd604608d0252790071f10095a600884a0007ce010037001f2a072327
  | 14 => 0x0078470462310070300092cd003f5a00ed1c03d7f903a202001f1604c515004a1803a5cd001f940045ae04f23e00f75b
  | _ => 0x009a82001277007f610043a4000f0f01edf9000411022beb00250a00824200943501021700129200101900980a0022b0

def program (g h : Fin 16) := (codes h >>> (24*g.val)) % 2^24
def seed (g h : Fin 16) (a b : Bool) :=
  0x97d ||| (a.toNat <<< 1) ||| (b.toNat <<< 7) ||| (program g h <<< 25)

abbrev Base (x : Nat) (a b : Bool) :=
  Safe x ∧ enable (resume x)=a ∧ date x=(if a && !b then 12 else 20) ∧ incoming x=b

abbrev Results (x : Nat) (g h : Fin 16) (a v : Bool) :=
  output x 0=nand a v ∧ output x 10=Program.value g a v ∧
  output x 11=Program.value h a v

abbrev Checked (g h : Fin 16) (a b v : Bool) :=
  let x := seed g h a b
  let z := replace x v
  Base x a b ∧ Results z g h a v ∧
    172 ≤ date x+4+atTime z 11 ∧ date x+4+atTime z 11 ≤ 316


def check (g h : Fin 16) (a v : Bool) (i t : Nat) (b : Bool) :=
  if i=11 then b == nand a v
  else if i=1 then b == Program.value g a v
  else if i=0 then b == Program.value h a v && 172 ≤ t && t ≤ 316
  else true

abbrev Verified (h : Fin 16) :=
  ∀ g : Fin 16, ∀ a b v : Bool,
    let x := seed g h a b
    Base x a b ∧ verify (check g h a v) (resume (replace x v)) 11 (date x+8) 38=true

set_option maxRecDepth 12000
set_option maxHeartbeats 40000000

private theorem c0 : Verified 0 := by decide +kernel
private theorem c1 : Verified 1 := by decide +kernel
private theorem c2 : Verified 2 := by decide +kernel
private theorem c3 : Verified 3 := by decide +kernel
private theorem c4 : Verified 4 := by decide +kernel
private theorem c5 : Verified 5 := by decide +kernel
private theorem c6 : Verified 6 := by decide +kernel
private theorem c7 : Verified 7 := by decide +kernel
private theorem c8 : Verified 8 := by decide +kernel
private theorem c9 : Verified 9 := by decide +kernel
private theorem c10 : Verified 10 := by decide +kernel
private theorem c11 : Verified 11 := by decide +kernel
private theorem c12 : Verified 12 := by decide +kernel
private theorem c13 : Verified 13 := by decide +kernel
private theorem c14 : Verified 14 := by decide +kernel
private theorem c15 : Verified 15 := by decide +kernel

theorem verified (h : Fin 16) : Verified h := by
  match h with
  | ⟨0,_⟩ => exact c0
  | ⟨1,_⟩ => exact c1
  | ⟨2,_⟩ => exact c2
  | ⟨3,_⟩ => exact c3
  | ⟨4,_⟩ => exact c4
  | ⟨5,_⟩ => exact c5
  | ⟨6,_⟩ => exact c6
  | ⟨7,_⟩ => exact c7
  | ⟨8,_⟩ => exact c8
  | ⟨9,_⟩ => exact c9
  | ⟨10,_⟩ => exact c10
  | ⟨11,_⟩ => exact c11
  | ⟨12,_⟩ => exact c12
  | ⟨13,_⟩ => exact c13
  | ⟨14,_⟩ => exact c14
  | ⟨15,_⟩ => exact c15
  | ⟨_+16,l⟩ => omega

end Rule30.Quick.Return.Pair
