import Rule30.HiddenTileYewVisits

/-! For a single follow-up lookup, 128 revolutions of the stock
suffice in place of the general two-to-the-width bound. -/
namespace Rule30.HiddenTile.Yew.Short
open Ruler (frame)
open Rotor.Front.Pair.Compass (bit stock)
open Difference.Pivot.Port (Card paint)

def clock (t : Nat) :=
  (1361171121371864713440385206019090060187189872596201942758811 >>> (2*(t%101)))%4
def wheel (w : Nat) : Nat → Nat
  | 0 => w
  | t+1 => (tick (2^13*clock t+wheel w t))%2^13

variable {y : Row} {c : Card} {n : Nat}

theorem rail (y : Row) (t : Nat) : Strip (frame (closed y) t) (-1) 2 (clock t) := by
  have a : ∀i≥ -1,closed y i=stock 65 i := by
    intro i l
    rw [closed,if_neg (by omega),stock]
    exact bit.same (by omega)
  have z : ∀u : Fin 101,∀i : Fin 2,
      bit (1+↑i.val+11*↑u.val)=(clock u.val).testBit i.val := by decide +kernel
  intro i l
  rw [Ruler.same a t _ (by omega),Rotor.Front.Pair.Compass.DoubleTape.phase,stock,
    bit.same (j:=1+↑i+11*↑(t%101)) (by omega),z ⟨t%101,by omega⟩ ⟨i,l⟩]
  simp [clock]

theorem move (c : Card) (y : Row) (t : Nat) :
    Strip (frame (closed (paint 0 c y)) t) (-14) 13 (wheel c.bits t) ∧
    wheel c.bits t<2^13 := by
  induction t with
  | zero =>
    rw [Ruler.origin,wheel]
    constructor
    · intro i l
      rw [closed,if_pos (by omega),paint,if_neg (by omega),
        show (-14+↑i-(0-14):Int).toNat=i by omega]
    obtain ⟨a,b⟩ := c;cases a <;> cases b <;> decide
  | succ t ih =>
    have a := Pace.join (j:= -1) (l:=13) ih.1 (rail _ t) ih.2
    rw [wheel]
    exact ⟨a.next.trim (by decide) rfl,Nat.mod_lt _ (by decide)⟩


private theorem roll (w n t : Nat) :
    wheel w (101*n+t)=wheel (wheel w (101*n)) t := by
  induction t with
  | zero => rw [wheel,Nat.add_zero]
  | succ t ih =>
    rw [Nat.add_succ,wheel,wheel,ih,clock,clock,show (101*n+t)%101=t%101 by omega]

def marks (c : Card) : Nat := match c.first,c.second with
  | false, false => 0xc02c50bb8d161bc27b8f8ce960f02d80b7cd6c18b26d8f7cee60dc2cd0bfcd2c1ae2718fcceae0e92d78b34d4a19f2618f3cec00c22c48bb4d121be27a0f80e920f22d98b74d6a18826c0f74ee20df2cc0bf0d2a1ad2708fc4eaa0ea2d60b3cd4e19d2600f34ec60c12c58bbcd141bd27b0f88e940f12d88b78d6e18a26d0f78ee40dd2cd8bf8d2e1af2710fc8eac0e82d70b30d4819e2610f38ec20c32c40bb0d101bf27a8f84e900f32d90b70d6818926c8f70ee00de2cc8bf4d281ac2700fc0ea80eb2d68b38d4c19c2608f30ec40c0
  | false, true => 0x402a20850c3210d2210c8cf5e0522ab8838c1211622d8cf0f7c0472a00840c3e10a2238c98f520562a98820c1a11222f0ce8f740402a20850c3210d2210c8cf5e0522ab8838c1211622d8cf0f7c0472a00840c3e10a2238c98f520562a98820c1a11222f0ce8f740402a20850c3210d2210c8cf5e0522ab8838c1211622d8cf0f7c0472a00840c3e10a2238c98f520562a98820c1a11222f0ce8f740402a20850c3210d2210c8cf5e0522ab8838c1211622d8cf0f7c0472a00840c3e10a2238c98f520562a98820c1a11222f0ce8f74040
  | true, false => 0x4c01e69d8c18258b1779a2837a4f61f11d281e25b116f1adc3144da1ef1dc81ba59b17f1a5c35e4e21f91d581d05ae1661a9033c4c21e71d841865881761a2037e4f51f09d201e65b216e1ad03124d91ee1dc01bc59917e9a503584e01f81d501d65ad1671a983384c11e61d8818058a1771a2c3784f71f19d2c1e05b016f9ad83164db1ef9dcc1b859a17f9a5835c4e31f99d5c1d25af1669a9433e4c31e79d801845891769a2437c4f41f01d241e45b316e9ad43104d81ee9dc41be59817e1a5435a4e11f89d541d45ac1679a9c33a4c0
  | true, true => 0x4401909eb40a2555106182c22a45819f9ef408854210998702124451929eac0a8551105983c22045d19c1ee408454610b186821e4401909eb40a2555106182c22a45819f9ef408854210998702124451929eac0a8551105983c22045d19c1ee408454610b186821e4401909eb40a2555106182c22a45819f9ef408854210998702124451929eac0a8551105983c22045d19c1ee408454610b186821e4401909eb40a2555106182c22a45819f9ef408854210998702124451929eac0a8551105983c22045d19c1ee408454610b186821e440

def digit (c : Card) (t : Nat) := (marks c >>> (13*t))%8192

set_option maxHeartbeats 8000000
set_option maxRecDepth 4000

private theorem step (c : Card) : ∀i : Fin 128,
    wheel (digit c i.val) 101=digit c (i.val+1) := by
  obtain ⟨a,b⟩ := c;cases a <;> cases b <;> decide +kernel

theorem returns (c : Card) : wheel c.bits 12928=c.bits := by
  have d : digit c 0=c.bits ∧ digit c 128=c.bits := by
    obtain ⟨a,b⟩ := c;cases a <;> cases b <;> decide +kernel
  have h (i : Nat) (l : i≤128) : wheel c.bits (101*i)=digit c i := by
    induction i with
    | zero => exact d.1.symm
    | succ i ih =>
      rw [Nat.mul_succ,roll,ih (by omega)]
      exact step c ⟨i,by omega⟩
  exact (h 128 (by omega)).trans d.2

end Rule30.HiddenTile.Yew.Short
