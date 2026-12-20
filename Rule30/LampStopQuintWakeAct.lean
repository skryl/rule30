import Rule30.LampStopQuintWakeTravel

/-!
The program and both input literals occupy disjoint sites.
A command mask flips at most three sites of a common template.
-/
namespace Rule30.LampStop.Quint.Wake.Act
set_option Elab.async false
set_option maxHeartbeats 30000000
set_option maxRecDepth 22000

abbrev Op := Fin 16
def template : Nat := 0x430e410adee5921b2ab9fc10963c7ea15c280f1a445da7fc310298fa0605c93

def mask : Op → Nat
  | 0 => 0x900000000080000
  | 1 => 0x80000000000
  | 2 => 0x40200000
  | 3 => 0x2000000
  | 4 => 0x2080000080000
  | 5 => 0x0
  | 6 => 0x100000000080000
  | 7 => 0x1000000004000000
  | 8 => 0x2000000080000
  | 9 => 0x40000000000
  | 10 => 0x100000004200000
  | 11 => 0x800000000
  | 12 => 0x80000
  | 13 => 0x2000000000000
  | 14 => 0x42200000
  | _ => 0x4000000

def data (g : Op) (b c : Bool) :=
  (template ^^^ mask g) ||| (b.toNat <<< 9) ||| (c.toNat <<< 20)
def eval (g : Op) (b c : Bool) := g.val.testBit (2*b.toNat+c.toNat)

theorem pins (g : Op) (b c : Bool) :
    (data g b c).testBit 9=b ∧ (data g b c).testBit 20=c := by
  revert g b c
  decide +kernel

theorem rest (g : Op) (b c : Bool) (n : Nat) (a : n≠9) (d : n≠20) :
    (data g b c).testBit n=(template ^^^ mask g).testBit n := by
  have t (v : Bool) (k : Nat) (l : k≠n) : (v.toNat <<< k).testBit n = false := by
    cases v
    · simp
    change ((1:Nat) <<< k).testBit n=false
    rw [Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow,decide_eq_false l]
  rw [data,Nat.testBit_or,Nat.testBit_or,t b 9 (Ne.symm a),t c 20 (Ne.symm d)]
  simp

end Rule30.LampStop.Quint.Wake.Act
