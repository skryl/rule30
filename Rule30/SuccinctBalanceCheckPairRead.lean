import Rule30.SuccinctBalanceCheckPairProgram

/-! Isolate the inputs and bound the size. Each step acts on two raw sites of the running orbit. -/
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

theorem single (w u : List Bool) (v y : Pairs) (b : Bool) (z : Program) (i : Int)
    (d : w.length=u.length) (e : v.length=y.length)
    (h : Address.read w v (Scroll.pin w.length i)=Address.read u y (Scroll.pin w.length i)) :
    rowAt w v b z i=rowAt u y b z i := by
  rw [rowAt,rowAt,e]
  split
  · rfl
  simp only [Scroll.line,Wall.startFrom,(size w).1,(size u).1,d]
  by_cases g : i≤ -2
  · rw [if_pos g,if_pos g]
    rw [Scroll.pin,if_pos g] at h
    exact isolate _ _ _ _ _ e (matchWest w u v y _ h)
  rw [if_neg g,if_neg g,LampStop.Carrier29.board,LampStop.Carrier29.board]
  rw [Scroll.pin,if_neg g,d] at h
  split
  · rfl
  apply matchEast
  · rw [(size w).1,(size u).1,d]
  exact matchSlots _ _ _ d h

theorem budget (z : Program) :
    2*z.length≤(code z).length ∧ (code z).length≤10*z.length := by
  induction z with
  | nil => simp [code]
  | cons g z ih =>
    have h := gates g false false
    rw [show code (g::z)=text g.val++code z by simp [code],
      List.length_append,(actions g false false).1,List.length_cons]
    omega

def registers (x : Row) (m k : Nat) (z : Program) :=
  let n := (code z).length
  let y := run x (first m k+2*n)
  let i := location m k-↑n
  (y i,y (i-4))

theorem read (w : List Bool) (v : Pairs) (b : Bool) (p q : Program) :
    registers (rowAt w v b (p++q)) w.length v.length p=eval (Series.inputBit w v) b p := by
  have h := execute w v b p q
  have f : ∀s t : Bool, (pairCode s t).testBit 0=s ∧ (pairCode s t).testBit 4=t := by decide
  have u := h 0 (by decide)
  have r := h 4 (by decide)
  rw [Int.natCast_zero,Int.sub_zero,(f _ _).1] at u
  rw [(f _ _).2] at r
  exact Prod.ext u r

/-- Apply the operation to the two actual input sites. No decoded
argument from an earlier run is needed. -/
theorem physical (w : List Bool) (v : Pairs) (b : Bool) (p q : Program) (g : Fin 16) :
    let x := rowAt w v b (p++g::q)
    let r := registers x w.length v.length
    r (p++[g])=(out g.val (r p).1 (r p).2,keep g.val && (r p).2) := by
  have e (a b : Bool) (z : Program) : eval a b (z++[g])=
      (out g.val (eval a b z).1 (eval a b z).2,keep g.val && (eval a b z).2) := by
    induction z generalizing a b with
    | nil => rfl
    | cons f z ih => rw [List.cons_append,eval,eval,ih]
  have h := read w v b (p++[g]) q
  rw [List.append_assoc,List.singleton_append,e,←read w v b p (g::q)] at h
  exact h

end PairGate
end Router.Scroll

end Rule30.Succinct.Charge.Check.Switching
