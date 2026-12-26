import Rule30.SuccinctBalanceCheckPairStart

/-! Use one shared western command stream for any pair of two-bit inputs. -/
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

/-- Shield the next three cells against any contents of the register. -/
def letter (d : Nat) : Script.Letter :=
  if h : (d.testBit 0 || (d.testBit 1 ^^ d.testBit 2))=true then
    ⟨d.testBit 0,d.testBit 1,d.testBit 2,h⟩ else ⟨true,false,false,rfl⟩

def text (g : Nat) : List Nat :=
  let code := [72114771,777527177,7527177,7211417171,7327177,7171,717177,71752177,
    717527177,77,71717171,732177,7211417777,752177,77752177,72114177][g]?.getD 0
  (List.range (table g).1).reverse.map (fun i => code/10^i%10)

def validSteps (y : Nat) : List Nat → Nat → Bool
  | [],x => x==y
  | d::z,x => decide (x<64) && guarded x.testBit &&
      validSteps y z (Complexity.Stride.Packed.update (2^6*d+x)%64)

def faithful (d : Nat) :=
  ((letter d).b==d.testBit 0) && ((letter d).c==d.testBit 1) && ((letter d).d==d.testBit 2)

set_option maxHeartbeats 16000000 in
theorem actions : ∀g : Fin 16, ∀a b : Bool,
    (text g.val).length=(table g.val).1 ∧ (text g.val).all faithful=true ∧
    validSteps (pairCode (out g.val a b) (keep g.val && b)) (text g.val) (pairCode a b)=true := by
  decide +kernel

variable {x : Row} {a : Int} {v r d n : Nat}

theorem turn (h : v<64) (g : guarded v.testBit=true)
    (s : Script.First x a v.testBit 6)
    (p : Script.First x (a-6) d.testBit 3) :
    Script.First (run x 2) (a-1) (Complexity.Stride.Packed.update (2^6*d+v)%64).testBit 6 := by
  have e : Script.First x a (2^6*d+v).testBit 9 := by
    intro i l
    rw [Nat.testBit_two_pow_mul_add (i:=6) d h]
    split
    next b => exact s i b
    next b =>
      rw [show a-↑i=a-6-↑(i-6:Nat) by omega]
      exact p _ (by omega)
  have r : guarded (2^6*d+v).testBit=true := by
    rw [Complexity.Stride.openEnd] at g ⊢
    simp only [Nat.testBit_two_pow_mul_add (i:=6) d h,if_pos (show 0<6 by decide),
      if_pos (show 1<6 by decide),if_pos (show 2<6 by decide)]
    exact g
  exact reach (n:=1) (v:=2^6*d+v) (by rw [valid,r,valid];simp) e

end PairGate
end Router.Scroll

end Rule30.Succinct.Charge.Check.Switching
