import Rule30.HiddenTileMastWall

/-! Two disjoint persistent settings. A row in the cold setting
uses thirteen entrance sites. The hot setting uses thirty-two.
Both settings allow every possible eastern continuation. -/
namespace Rule30.HiddenTile.Mast
open Acorn (packed)

def base (b : Bool) : Nat := if b then 26 else 8
def width (b : Bool) : Nat := if b then 32 else 13

def fixed (b : Bool) : Nat → Nat
  | 0 => if b then 0x2cc9dc7 else 0xc6
  | 1 => if b then 0x277e468 else 0x6a
  | 2 => if b then 0x3903ead else 0xaa
  | 3 => if b then 0xf842a4 else 0xaa
  | 4 => if b then 0x10ce6bf else 0xaa
  | 5 => if b then 0x1973a80 else 0xaa
  | 6 => if b then 0xf1cac1 else 0xaa
  | 7 => if b then 0x31a7a62 else 0xaa
  | 8 => if b then 0x1ab8bb7 else 0xab
  | 9 => if b then 0x2a8d890 else 0xa8
  | 10 => if b then 0x2ad4df9 else 0xad
  | 11 => if b then 0x2a5740e else 0xa4
  | 12 => if b then 0x2bd1613 else 0xbe
  | 13 => if b then 0x285b33c else 0x82
  | _ => 0

def cover (b : Bool) : Nat → Nat
  | 0 => if b then 0x4445440544054405 else 0x44440444
  | 1 => if b then 0x4646044646040446 else 0x44440444
  | 2 => if b then 0x4444444444044444 else 0x88880888
  | 3 => if b then 0x4444044444040444 else 0x11110111
  | 4 => if b then 0x8880088888080888 else 0xa282a082
  | 5 => if b then 0x2220022222020222 else 0x5154115
  | 6 => if b then 0xa808a0288820a028 else 0xe2c6a446
  | 7 => if b then 0x2022222220222222 else 0x44554455
  | 8 => if b then 0x5414501444101014 else 0xc6c68446
  | 9 => if b then 0x40c048c8804048c8 else 0x44454445
  | 10 => if b then 0x514051501050515 else 0x46460446
  | 11 => if b then 0xe642a4426680a442 else 0x44444444
  | 12 => if b then 0x415441504154415 else 0x44440444
  | 13 => if b then 0xc6c6844646848442 else 0x44440444
  | _ => 0

def member (b : Bool) (p z : Nat) : Bool :=
  (z%2^base b == fixed b p) && (cover b p).testBit (z / 2^base b)

def probe (n z : Nat) : Bool := ((z>>>5) % 2^n == 0x546c4 % 2^n)

def advance (b : Bool) (p z : Nat) (d : Bool) :=
  packed (clock p) (z + 2^width b * d.toNat) % 2^width b

def Valid (b : Bool) (p z : Nat) : Prop :=
  (clock p || z.testBit 0)=(clock p || shield p) ∧
  (probe (if b then 19 else 8) z=true ↔ b=true ∧ p=9) ∧
  ∀ d : Bool, member b ((p+1)%14) (advance b p z d)=true

instance (b : Bool) (p z : Nat) : Decidable (Valid b p z) := by
  unfold Valid
  infer_instance

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
theorem audited : ∀ b : Bool, ∀ p : Fin 14, ∀ i : Fin 64,
    (cover b p.val).testBit i.val=true →
    Valid b p.val (fixed b p.val + 2^base b * i.val) := by
  decide +kernel

theorem closed {b : Bool} {p z : Nat} (g : member b p z=true)
    (l : p<14) (u : z<2^width b) : Valid b p z := by
  simp only [member,Bool.and_eq_true,beq_iff_eq] at g
  have h : z / 2^base b < 64 := by
    cases b <;> simp [base,width] at * <;> omega
  have a := audited b ⟨p,l⟩ ⟨_,h⟩ g.2
  dsimp only at a
  rw [←g.1,Nat.mod_add_div] at a
  exact a

end Rule30.HiddenTile.Mast
