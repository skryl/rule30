import Rule30.CouplerStripeRiseScriptBeat

/-! A command appears as the actual marker bit at a common
coordinate on two scans. Exactly one of the two next updates
toggles the cell immediately west. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Rise.Offset.Stop.Delay.Pair.Script
open Switch.Register (right Shared)
open Switch.Register (Cycle)
open Depth (spot slot)
attribute [local irreducible] Switch.Register.right
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

def Drive (x : Row) (s : Nat) (i : Int) (b : Bool) :=
  right x (tick s) i=b ∧
  right x (tick s+1) (i-1)=(right x (tick s) (i-1) ^^ b)

def Action (x : Row) (m s : Nat) (i j : Int) :=
  Visit x (tick s) i ∧ Visit x (tick (skip m s)) j ∧
  Write x m s i ∧ Write x m (skip m s) j

structure Instruction (x : Row) (m s : Nat) (b : Bool) : Prop where
  verdict : Turn x m s b
  physical : ∃i j,Rank m i ∧ Rank (m+2) j ∧ j<i-2 ∧
    slot (flight j)<slot (flight i) ∧
    Action x m s (if b then j else i) (if b then i else j) ∧
    Drive x s i (!b) ∧ Drive x (skip m s) i b

variable {x : Row} {m s t : Nat} {i j : Int}

theorem distinct (e : Rank m i) (w : Rank (m+2) j) : j<i-2 := by
  obtain ⟨u,z⟩ := rank (m+1)
  have r := e.next z
  have l := z.next w
  by_cases q : u=i-1
  · subst u
    exact gap e z w
  omega

theorem slots (l : j<i-2) (d : i<0) : slot (flight j)<slot (flight i) := by
  unfold slot flight
  omega

theorem drive (p : Rank m i) {b : Bool} (d : right x (tick s) i=b)
    (h : Visit x (tick s) j) (l : j≤i) : Drive x s i b := by
  have := p.depth
  refine ⟨d,?_⟩
  rw [Switch.Register.advance,Int.sub_add_cancel,show i-1+2=i+1 by omega,
    h.first.clear (i+1) (by omega) (by omega),d,Bool.or_false]

theorem high (p : Rank m i) (h : Visit x (tick s) i) :
    Drive x s i true := drive p h.first.bit h (by omega)

theorem low (p : Rank m i) (h : Visit x (tick s) j) (l : j<i) :
    Drive x s i false :=
  drive p (h.first.clear _ l (by have := p.depth;omega)) h (by omega)

end Rule30.WriteChain.Select.Bank.Vote.Rise.Offset.Stop.Delay.Pair.Script
