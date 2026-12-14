import Rule30.TransitRippleFixed

/-!
Sixteen binary gates converge to one physical continuation. Rays
3, 1, 0 are the two operands and the target. An instruction fixes
the other twenty rays through ray 22. The two operands are restored
at the time the result is produced.
-/
namespace Rule30.Transit.Relay
open Packet (evolve)

abbrev Gate := Fin 16

structure Bits where
  u : Bool
  v : Bool
  t : Bool
  deriving DecidableEq, Repr

def eval (g : Gate) (u v : Bool) := g.val.testBit (u.toNat+2*v.toNat)

def compile (f : Bool → Bool → Bool) : Gate :=
  ⟨(f false false).toNat+2*(f true false).toNat+4*(f false true).toNat+
    8*(f true true).toNat,
    (show ∀ a b c d : Bool, a.toNat+2*b.toNat+4*c.toNat+8*d.toNat<16 by decide) _ _ _ _⟩

theorem complete (f : Bool → Bool → Bool) (u v : Bool) :
    eval (compile f) u v=f u v := by
  have h : ∀ a b c d : Bool,
      let n := a.toNat+2*b.toNat+4*c.toNat+8*d.toNat
      n.testBit 0=a ∧ n.testBit 1=b ∧ n.testBit 2=c ∧ n.testBit 3=d := by decide
  obtain ⟨a,b,c,d⟩ := h (f false false) (f true false) (f false true) (f true true)
  cases u <;> cases v
  · exact a
  · exact c
  · exact b
  · exact d

def entry (g : Gate) : Nat × Nat := match g.val with
  | 0  => (88,  0x423ad4)
  | 1  => (153, 0x7dcf04)
  | 2  => (190, 0x4fe274)
  | 3  => (227, 0x741cd0)
  | 4  => (15,  0x729420)
  | 5  => (28,  0x461134)
  | 6  => (62,  0x4fe280)
  | 7  => (99,  0x741c04)
  | 8  => (200, 0x42f220)
  | 9  => (53,  0x79e5f0)
  | 10 => (116, 0x471c54)
  | 11 => (7,   0x730db4)
  | 12 => (46,  0x4f7ce0)
  | 13 => (30,  0x4fe504)
  | 14 => (77,  0x788654)
  | _  => (67,  0x7419c0)

def delay (g : Gate) := (entry g).1
def Bits.data (d : Bits) := 8*d.u.toNat+2*d.v.toNat+d.t.toNat
def program (g : Gate) (d : Bits) := (entry g).2+d.data
def common (d : Bits) := 0x43a4a4+d.data
def Bits.mix (d : Bits) (g : Gate) : Bits := {d with t := d.t ^^ eval g d.u d.v}
def Bits.active (d : Bits) := d.u && !d.v
def Bits.turn (d : Bits) : Bits := ⟨!d.u,d.v ^^ !d.u,d.t ^^ d.active⟩
def Bits.next (d : Bits) (g : Gate) := ((d.mix g).turn).mix g
def launch (d : Bits) :=
  0x781830+8*(!d.u).toNat+2*d.v.toNat+(d.t ^^ d.u ^^ d.v).toNat

variable (g : Gate) (d : Bits)

theorem delay.bound : 7≤delay g ∧ delay g≤227 := by decide +revert +kernel

theorem Bits.cancel : (d.mix g).mix g=d := by simp [mix,Bool.xor_assoc]

theorem Bits.follow : (d.next g).mix g=(d.mix g).turn := by rw [next,cancel]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
theorem table : evolve (program g d) (delay g)=common (d.mix g) := by
  obtain ⟨u,v,t⟩ := d
  decide +revert +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
theorem feedback : evolve (common d) 256=common d.turn := by
  obtain ⟨u,v,t⟩ := d
  decide +revert +kernel

theorem issue : evolve (common d) 3=launch d := by
  obtain ⟨u,v,t⟩ := d
  decide +revert +kernel

end Rule30.Transit.Relay
