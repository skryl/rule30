import Rule30.CouplerStripeSelectLatchStored
import Rule30.CouplerStripeBankQueryWrites

/-! A folded boundary trace lets the two independent outputs leave the finite program. The clock loader needs only the first bit and the OR of the pair. -/
namespace Rule30.WriteChain.Select.Filter
open Switch.Register (right Shared)
open Latch (Inlet Carry State Op)
open Return (Lower)
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 2000000

def fold (a b : Bool) := (a,a || b)

def word (d : Nat) := if d%2=0 then 5927 else 19707

def front (d : Nat) (a b z : Bool) :=
  word d ||| ((Trail.fly (Latch.code a b z) d) <<< 16)

def obs (v : Nat) (t : Nat) := fold ((evolve v t).testBit 0) ((evolve v t).testBit 1)

def blank (d : Nat) := front d false false false

theorem width (d : Nat) : word d<2^16 := by
  unfold word
  split <;> decide

set_option maxHeartbeats 8000000 in
theorem common (d : Fin 4) (a b z : Bool) (t : Fin 3) :
    obs (front d.val a b z) (8+t.val)=obs (blank d.val) (8+t.val) := by
  decide +revert +kernel

theorem finished (d : Fin 4) (a b z : Bool) :
    let u := evolve (front d.val a b z) 11
    u.testBit 0=a ∧ u.testBit 1=false ∧ u.testBit 2=b := by
  decide +revert +kernel

theorem wires {x : Row} {u : Nat} (h : Match x 1 u 26) (t : Nat) (l : t≤11) :
    right x t 1=(evolve u t).testBit 0 ∧
    right x t 2=(evolve u t).testBit 1 ∧
    right x t 3=(evolve u t).testBit 2 := by
  exact ⟨by simpa using sound h t 0 (by omega),sound h t 1 (by omega),sound h t 2 (by omega)⟩

end Rule30.WriteChain.Select.Filter
