import Rule30.CompassBellApertureReturn

/-!
All 256 ternary truth tables use the same three literal sites.
Each table has one constant right word, independent of its inputs.
The left program, arrival time and moving coordinates are common.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Aperture.Digits.Ternary

open Watched.Control.Twelve
open Watched.Control.Twelve.Stagger.Return

abbrev Op := Fin 256

private def bases : List Nat := [
  0x1a55, 0x697d, 0xf1bacd, 0x39f7b5, 0x11c4fd, 0x18a97d, 0x2139ed35, 0x788af5,
  0x70f541, 0xe98e685, 0x788a85, 0x4d9f7b5, 0x389a6cd, 0x1d10f8bd, 0x2049fa85, 0x4c966cd,
  0xaa81, 0x9d681, 0xf83025, 0x81c4a5, 0x1be81, 0x118b5, 0x4f9e97d, 0x121e97d,
  0x4e837b5, 0x1c8b9b5, 0x210b9b5, 0x79b9b5, 0x1382c95, 0x410475, 0x799ac95, 0x1c018fb5,
  0x54b5, 0x1102ea5, 0x8328d, 0x1966cd, 0x13f9ac95, 0xf800b44d, 0x400e755, 0x4815ef5,
  0x194141, 0x7895ef5, 0x15f25, 0x1019f0d, 0x20911cd, 0x11e0d8a5, 0x25811cd, 0x3f01841,
  0xe94d8d, 0x220df95, 0x1e03ecd, 0x81457d, 0x91eef5, 0x8110475, 0x428d7b5, 0x401f475,
  0x7b9d1cd, 0xf30bacd, 0x8503ef5, 0x879b9b5, 0x115aa5, 0x26890475, 0x210285, 0x12085,
  0x12081, 0x91c75, 0x1193a4d, 0x381d475, 0xcdbd, 0xa97d, 0x849a515, 0x7879b5,
  0x3de0bb85, 0x779e2b5, 0x113455, 0x909d475, 0xe108ca5, 0x1f1e2b5, 0x1240c24d, 0x3f9d475,
  0x97181, 0x93e85, 0x75964b5, 0x8e19475, 0x5681, 0x5081, 0x380e185, 0x11508d,
  0x26c95ef5, 0x419e2b5, 0x134481f95, 0xe409f0d, 0x2618515, 0x115475, 0x39609f0d, 0x1c09f0d,
  0x913185, 0x7b99f0d, 0x10201e65, 0x7a8ec95, 0x240b44d, 0x1d04c75, 0x238c34d, 0x128ec95,
  0x3f158a5, 0x2495ef5, 0x1e14b55, 0x1c81da4d, 0x4213a4d, 0x2104c75, 0x8958a5, 0x40ec95,
  0x1e106cd, 0xe85475, 0x881f95, 0x389064d, 0x2083475, 0x3475, 0x962b5, 0x989ba5,
  0x1213a4d, 0x88d475, 0xe216c95, 0x789f0d, 0x715f95, 0x109f9b5, 0x1088c75, 0x11e85,
  0x114cd, 0x22114a5, 0x803f41, 0x10106cd, 0x38906cd, 0x8e1f581, 0x23b9da85, 0x1108fb5,
  0x815c95, 0x9782d85, 0xb615, 0x4b906cd, 0x20b90d, 0x1d297855, 0x811106cd, 0xf94a85,
  0x4e82c95, 0x9c145b5, 0x3f90be95, 0x101475, 0x106140b5, 0x10a7d, 0x9d122b5, 0x425837b5,
  0x400f3b5, 0x1cb8f3b5, 0x3a0238d, 0x10a87a4d, 0x4cc9d185, 0x1085475, 0x1f01475, 0x24840b5,
  0x195f25, 0xe683ecd, 0x104141, 0x969b185, 0x1f1ac95, 0x9596185, 0x1109ac95, 0xef05475,
  0x84141, 0x211ee65, 0x4141, 0x704035, 0xf1ac95, 0x3a305475, 0xf1e6cd, 0x1c91265,
  0x259decd, 0x9f85a4d, 0x1c1851cd, 0x10d94b55, 0x404c75, 0x1f05475, 0x3f122b5, 0x892f0d,
  0x209038d, 0x70c8a5, 0xbacd, 0x23884cd, 0x418c24d, 0x4a07a4d, 0x3a02065, 0x914fa5,
  0x106cd, 0x90114cd, 0x1e157b5, 0x3912c95, 0x858c24d, 0x192f0d, 0x838c24d, 0x219d94d,
  0x729d995, 0x781c95, 0x21586c95, 0x92081f25, 0x78c4a5, 0x128e4b5, 0x13184cd, 0x3f1e2b5,
  0x1c851f5, 0x80145b5, 0x2281f95, 0xe90475, 0x81b9b5, 0x113a5, 0x197815, 0xf1f475,
  0x3880f3b5, 0x8a040b5, 0x1f87a4d, 0x4987a4d, 0x431b9b5, 0x2040b5, 0x701475, 0x91f475,
  0x4187acd, 0x4199f0d, 0x4c81e65, 0x7b0238d, 0x1f962b5, 0x21f475, 0x904c75, 0x70962b5,
  0x8908035, 0x9284c75, 0x13135, 0x1394fa5, 0x4a07acd, 0x39840b5, 0x12962b5, 0xa0d5,
  0x104881cd, 0x3990475, 0xea88fb5, 0x1c93475, 0x83475, 0x92f0d, 0x4496c95, 0x205475,
  0x4e48bacd, 0x184c75, 0x86154c1, 0x1e01475, 0x7962b5, 0xe040b5, 0x110a485, 0x9c65]

def base (g : Op) := bases[g.val]?.getD 0
def payload (g : Op) (x y z : Bool) :=
  base g ||| (x.toNat <<< 1) ||| (y.toNat <<< 17) ||| (z.toNat <<< 18)

def value (g : Op) (x y z : Bool) := g.val.testBit (x.toNat+2*y.toNat+4*z.toNat)


private def Certified (g : Op) :=
  base g < 2^33 ∧ ∀ x y z : Bool,
    let w := payload g x y z
    w.testBit 0=true ∧ w.testBit 1=x ∧ w.testBit 17=y ∧ w.testBit 18=z ∧
    w ^^^ 2^1=payload g (!x) y z ∧ w ^^^ 2^17=payload g x (!y) z ∧
    w ^^^ 2^18=payload g x y (!z) ∧
    (after w 9)%2^43=Stagger.pattern true x (value g x y z)

/- Groups of sixteen keep the kernel reduction cache bounded. -/
private def Block (n : Fin 16) := ∀ i : Fin 16, Certified ⟨16*n.val+i.val,by omega⟩

set_option maxHeartbeats 80000000
set_option maxRecDepth 12000
private theorem block0 : Block 0 := by unfold Block Certified;decide +kernel
private theorem block1 : Block 1 := by unfold Block Certified;decide +kernel
private theorem block2 : Block 2 := by unfold Block Certified;decide +kernel
private theorem block3 : Block 3 := by unfold Block Certified;decide +kernel
private theorem block4 : Block 4 := by unfold Block Certified;decide +kernel
private theorem block5 : Block 5 := by unfold Block Certified;decide +kernel
private theorem block6 : Block 6 := by unfold Block Certified;decide +kernel
private theorem block7 : Block 7 := by unfold Block Certified;decide +kernel
private theorem block8 : Block 8 := by unfold Block Certified;decide +kernel
private theorem block9 : Block 9 := by unfold Block Certified;decide +kernel
private theorem block10 : Block 10 := by unfold Block Certified;decide +kernel
private theorem block11 : Block 11 := by unfold Block Certified;decide +kernel
private theorem block12 : Block 12 := by unfold Block Certified;decide +kernel
private theorem block13 : Block 13 := by unfold Block Certified;decide +kernel
private theorem block14 : Block 14 := by unfold Block Certified;decide +kernel
private theorem block15 : Block 15 := by unfold Block Certified;decide +kernel

private theorem all_blocks : ∀ n : Fin 16, Block n
  | ⟨0,_⟩ => block0
  | ⟨1,_⟩ => block1
  | ⟨2,_⟩ => block2
  | ⟨3,_⟩ => block3
  | ⟨4,_⟩ => block4
  | ⟨5,_⟩ => block5
  | ⟨6,_⟩ => block6
  | ⟨7,_⟩ => block7
  | ⟨8,_⟩ => block8
  | ⟨9,_⟩ => block9
  | ⟨10,_⟩ => block10
  | ⟨11,_⟩ => block11
  | ⟨12,_⟩ => block12
  | ⟨13,_⟩ => block13
  | ⟨14,_⟩ => block14
  | ⟨15,_⟩ => block15

  | ⟨n+16,_⟩ => by omega

private theorem table (g : Op) : Certified g := by
  have h := all_blocks ⟨g.val/16,by omega⟩ ⟨g.val%16,by omega⟩
  have e : (⟨16*(g.val/16)+g.val%16,by omega⟩ : Op)=g := by apply Fin.ext;simp;omega
  exact e ▸ h

theorem bound (g : Op) : base g<2^33 := (table g).1

theorem enters (g : Op) (x y z : Bool) :
    Enters 9 (payload g x y z) x (value g x y z) := by
  obtain ⟨a,_,_,_,_,_,_,b⟩ := (table g).2 x y z
  obtain ⟨c,d⟩ := drain a 9 0
  rw [Nat.zero_add] at c d
  exact ⟨c,by rw [d];exact b⟩

theorem literals (g : Op) (n : Nat) (x y z : Bool) :
    let s := line 9 n (payload g x y z)
    let d := 4*n+9
    s (site d 1)=x ∧ s (site d 17)=y ∧ s (site d 18)=z ∧
    Watched.flip s (site d 1)=line 9 n (payload g (!x) y z) ∧
    Watched.flip s (site d 17)=line 9 n (payload g x (!y) z) ∧
    Watched.flip s (site d 18)=line 9 n (payload g x y (!z)) := by
  obtain ⟨_,a,b,c,d,e,f,_⟩ := (table g).2 x y z
  simp only [line,Stagger.Return.read,edit,a,b,c,d,e,f,and_self]

end Rule30.Rotor.Front.Pair.Compass.Bell.Aperture.Digits.Ternary
