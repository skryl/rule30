import Rule30.CouplerStripeRiseRelayCycle

/-! At arbitrarily deep positions one setup gives recurring
physical NAND and OR writes, an address chosen by XOR and an
exact marker report. All three initial pins are independent. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Rise.Offset.Stop.Delay.Relay
open Switch.Register (right Shared)
open Switch.Register (Cycle)
open Depth (spot slot)
attribute [local irreducible] Switch.Register.right
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

structure Operation (x : Row) (m : Nat) (i : Int) (e : Nat) (u z : Bool) : Prop where
  gates : Writes x m i e u z
  route : ∀b n,Choice x m i e u z b n
  cycle : Cycle x (i-2) (Rise.pulse m*4)
  port : (∃t,Payload.Port (row x e) t (i-1)) ↔ z≠u

theorem operation {x : Row} {m e : Nat} {i : Int} {u z : Bool}
    (p : Pins x i e u z) (h : Setup m i e) (l : 0<m) (g : Pivot.Edge x) :
    Operation x m i e u z :=
  ⟨circuit p h,choice p h l g,p.restore h,xorPort p h g⟩

theorem relay (d : Nat) :
    ∃m i e,d<m ∧ m≤d+2 ∧ ↑d< -i ∧ Setup m i e ∧
      (∀u z y,Pins (load i e u z y) i e u z ∧ load i e u z y (i-2)=y ∧
        Operation (load i e u z y) m i e u z) ∧
      (∀u z t,(right (load i e u z false) t (i-2) ^^
        right (load i e u z true) t (i-2))=true) := by
  obtain ⟨m,i,e,l,v,h⟩ := supply (d+1)
  have a := h.rank.depth
  exact ⟨m,i,e,by omega,by omega,by omega,h,fun u z y =>
    ⟨pins ..,base ..,operation (pins ..) h (by omega) (edge h ..)⟩,other i e⟩

end Rule30.WriteChain.Select.Bank.Vote.Rise.Offset.Stop.Delay.Relay
