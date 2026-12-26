import Rule30.SuccinctBalanceCheckAddress

/-! All sixteen binary gates in one six-site moving register. Every affine instruction preserves the second operand. -/
namespace Rule30.Succinct.Charge.Check.Switching
open LampStop.Carrier29.Rim.Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner.Product.Checker hiding right
open ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Growth (triple)
open Grid.Revisit.Visit.Quad.Pulse.Beat.Toggle (trit)
open WriteChain.Select.Bank.Vote hiding seed
open WriteChain.Switch.Register (right start advance add)
set_option Elab.async false
set_option maxHeartbeats 3400000
set_option maxRecDepth 4100
attribute [local irreducible] Rule30.run right

open ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short
open LampStop.Carrier29.Rim.Adjust.Quarter.Duet.Bridge hiding phase
open WriteChain.Select.Bank.Vote.East.Ruler.Program hiding start same
open Drive.Return hiding start
open Rule30.Plan.Packed (pack pack_bit)
attribute [local irreducible] Drive.cell
open Selector (Machine)
set_option maxRecDepth 10000
namespace Router.Scroll
open Selector
open Rule30.Complexity.Stride
open Rings.Pilot.Route.Runner.Product (Pairs dot)

open LampStop.Carrier29 hiding start
open Rule30.RingScan.Carry
open Grid.Revisit.Visit.Quad.Pulse.Beat.Toggle (Shows)
open Rings.Pilot.Route hiding right
open Runner
open Dial.FourBit.Port
open ForwardLoom.Bobbin.Relay.Shadow.Control (drop)
set_option maxHeartbeats 7200000


namespace PairGate

def valid (x y : Nat) : Nat → Bool
  | 0 => x%64==y
  | n+1 => guarded x.testBit && valid (Complexity.Stride.Packed.update x) y n

/-- A six-site output in standard form. Each turn needs three more
sites on its west and constrains no sites at all on its east. -/
theorem reach {x : Row} {a : Int} {v r n : Nat} (h : valid v r n=true)
    (s : Script.First x a v.testBit (6+3*n)) :
    Script.First (run x (2*n)) (a-↑n) r.testBit 6 := by
  induction n generalizing v x a with
  | zero =>
    rw [valid,beq_iff_eq] at h
    subst r
    intro i l
    have w : i<6 := l
    rw [Nat.mul_zero,run,Int.natCast_zero,Int.sub_zero,s i (by omega)]
    change v.testBit i=(v%2^6).testBit i
    rw [Nat.testBit_mod_two_pow,decide_eq_true w,Bool.true_and]
  | succ n ih =>
    rw [valid,Bool.and_eq_true] at h
    rw [show 2*(n+1)=2+2*n by omega,run_add,show a-↑(n+1:Nat)=a-1-↑n by omega]
    apply ih h.2
    intro i l
    rw [Complexity.Stride.Packed.bits,Complexity.Stride.advance,Complexity.Stride.pair,
      s i (by omega),s (i+1) (by omega),s (i+2) (by omega),s (i+3) (by omega)]
    cases i with
    | zero => exact shield _ _ _ _ _ h.1
    | succ i =>
      rw [show a-↑(i+1:Nat)+1=a-i by omega,s i (by omega)]
      rfl

def table (g : Nat) : Nat × Nat :=
  [(8,11669135),(9,44673911),(7,677575),(10,358682255),
   (7,1129367),(4,551),(6,205351),(8,11033127),
   (9,127228455),(2,55),(8,2236967),(6,221079),
   (10,706809487),(6,193223),(8,7646071),(8,2166415)][g]?.getD (0,0)

def keep (g : Nat) := (g.testBit 0 ^^ g.testBit 1)==(g.testBit 2 ^^ g.testBit 3)
def out (g : Nat) (a b : Bool) := g.testBit (a.toNat+2*b.toNat)
def pairCode (a b : Bool) := 12+a.toNat+16*b.toNat
def field (g : Nat) (a b : Bool) := pairCode a b+64*(table g).2

set_option maxHeartbeats 18000000 in
theorem gates : ∀g : Fin 16, ∀a b : Bool, 2≤(table g.val).1 ∧ (table g.val).1≤10 ∧
    valid (field g.val a b) (pairCode (out g.val a b) (keep g.val && b)) (table g.val).1=true := by
  decide +kernel

end PairGate
end Router.Scroll

end Rule30.Succinct.Charge.Check.Switching
