import Rule30.CouplerStripeRiseRelayChoice

/-! The two inputs and the starting target are literal cells
of a finite initial patch. Complementing the starting target
complements each subsequent target, including at any gate. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Rise.Offset.Stop.Delay.Relay
open Switch.Register (right Shared)
open Switch.Register (Cycle)
open Depth (spot slot)
attribute [local irreducible] Switch.Register.right
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

def load (i : Int) (e : Nat) (u z y : Bool) : Row := fun j =>
  if i<j then right seed e j else if j=i then u else
  if j=i-1 then z else if j=i-2 then y else false

variable {m n e : Nat} {i : Int} {u z y : Bool}

theorem pins (i : Int) (e : Nat) (u z y : Bool) : Pins (load i e u z y) i e u z := by
  constructor
  · intro j l
    simp [load,show i<j by omega]
  · simp [load]
  · simp [load,show ¬i<i-1 by omega,show i-1≠i by omega]

theorem base (i : Int) (e : Nat) (u z y : Bool) : load i e u z y (i-2)=y := by
  simp [load,show ¬i<i-2 by omega,show i-2≠i by omega,show i-2≠i-1 by omega]

theorem edge (h : Setup m i e) (u z y : Bool) : Pivot.Edge (load i e u z y) := by
  have d := h.rank.depth
  apply Flow.boundedEdge (m:=i-2) _ (31-(i-2)).toNat
  · rw [show i-2+↑(31-(i-2)).toNat=31 by omega,(pins ..).head _ (by omega)]
    exact Flow.beacon true e
  intro j l
  simp [load,show ¬i<j by omega,show j≠i by omega,show j≠i-1 by omega,show j≠i-2 by omega]

theorem other (i : Int) (e : Nat) (u z : Bool) (t : Nat) :
    (right (load i e u z false) t (i-2) ^^ right (load i e u z true) t (i-2))=true := by
  have h : Shared (i-2+1) (load i e u z false) (load i e u z true) := by
    intro j l
    simp [load,show j≠i-2 by omega]
  rw [Switch.Register.flip h,base,base]
  rfl

end Rule30.WriteChain.Select.Bank.Vote.Rise.Offset.Stop.Delay.Relay
