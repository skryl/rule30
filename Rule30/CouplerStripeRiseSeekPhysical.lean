import Rule30.CouplerStripeRiseSeekSingle

/-! The accepted event samples a physical toggle with a
low eastern input. The observer never supplies an operand to
the automaton and never needs the rank as advice. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Rise.Offset.Stop.Delay.Relay.Seek
open Switch.Register (right Shared)
open Switch.Register (Cycle)
open Depth (spot slot)
open Pair.Script (skip jump Small Turn Seen)
attribute [local irreducible] Switch.Register.right
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

def Toggle (x : Row) (i : Int) (t : Nat) :=
  right x t i=false ∧ right x (t+1) (i-2)≠right x t (i-2)

variable {x data : Row} {m r e : Nat} {i j : Int} {u z : Bool}

theorem physical (p : Pins x i e u z) (h : Setup m i e) (k : Nat) :
    Toggle x i (beat m e true k) ↔ u=true ∧ z=false := by
  rw [Toggle,p.marker h,(p.nand h k).2]
  cases right x (beat m e true k) (i-2) <;> cases u <;> cases z <;> decide

theorem both (h : Setup m i e) (l : 0<m) (v : j<i-1) (q : Hole r j)
    (u z : Bool) (f : Finite data) (n : Nat) :
    let y := mount i j e u z data
    (Read y n ↔ n=m ∧ u=true ∧ z=false) ∧
      (Read y n ↔ n=m ∧ Toggle y i (wait e+tick (start n))) := by
  have p := mounted v e u z data
  have d := aloneRead p h (finite i j e u z f) n
  have a := d.trans (guarded h l v q u z f n)
  refine ⟨a,?_⟩
  dsimp only
  rw [a]
  by_cases b : n=m
  · rw [b,(clocks m).1,(date h l true 20).2,physical p h]
  simp [b]

theorem singleInput (h : Setup m i e) (l : 0<m) (u z : Bool) (n : Nat) :
    Read (load i e u z false) n ↔ n=m ∧ u=true ∧ z=false :=
  (aloneRead (pins ..) h (edge h ..) n).trans (bare h l u z n)

end Rule30.WriteChain.Select.Bank.Vote.Rise.Offset.Stop.Delay.Relay.Seek
