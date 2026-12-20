import Rule30.GridRevisitPulse23LogicAdder

/-!
All 256 three-input truth tables use the very same rows. A table selects
an observation location and a delay from zero to seven. A separate
causal chain through the generated parity cell appears in Logic.chain.
-/
namespace Rule30.Grid.Revisit.Pulse23
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
set_option maxHeartbeats 13000000
set_option maxRecDepth 8000
set_option Elab.async false

namespace Logic

set_option maxHeartbeats 54000000
set_option exponentiation.threshold 4000

abbrev Gate := Fin 256

def table (g : Gate) (a b s : Bool) := g.val.testBit (4*s.toNat+2*a.toNat+b.toNat)

/-- Low 9 bits are the offset, high 3 the delay, in entry order. -/
def addresses : Nat :=
  0x212d06611713a2940710ba00448404e4d40752ab4c80b41341051070d40da2988bb09ea832894bb0650ae05f2c02b308c0a90921060601090f10c804547f0412e04a068c0a029727907d4e5aff0df0724af2622962716dd0bf4aec954df2cf0d00bd10f2ae05b1330f80dc26708a0b107905c0982610c327e12f0c70fc1200426d40464dba71a7727aec425728005410b2c20894dc0dd4c010809507f4cb2762de2d84a6a7a2c60b06c60e90634880482840004912da27708f2ce0c167f00700f0856454ce2824dd0c62cb008b010492df0740770f011a0b60cf6a60b90882b12ac8622a807607b0d649c06a0c407e0574800e50aa2d48732db09605d08004c28807306d12c1260a628749b25b26f06109a06b26c06807c1361022b80990ff26d4bd4768b70e02c36e10a810a0e727208d0c92bb08706f0700ce06c0822d724306e04b30910d2c826a6fe05a2dd0f36ebcdd06408e88f4860788c90a10c00ac0f20621000831350cb4680cc4e80b725909f01d0941112b414409d0470d9005

def offset (g : Gate) := (addresses >>> (12*g.val))%512
def delay (g : Gate) := (addresses >>> (12*g.val+9))%8

theorem complete (g : Gate) :
    offset g<372 ∧ 2*delay g≤offset g ∧
    ∀a b s : Bool,(evolve a b s (delay g)).testBit (offset g)=table g a b s := by
  revert g;decide +kernel

theorem every {v : List Op} {b : Bool} {i m : Nat}
    (l : Legal v b.toNat) (p q : Bank.Data) (e : i<m) (g : Gate) :
    raw (input b v p q) (stamp b v m+delay g) (lane v i+offset g)=
      table g (p i) (q i) (odd (value v b.toNat)) := by
  obtain ⟨r,c,u⟩ := complete g
  rw [sample l p q e _ _ c r,u]

end Logic

end Rule30.Grid.Revisit.Pulse23
