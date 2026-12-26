import Rule30.SuccinctBalanceCheckLaunch

/-! A single finite initial configuration performs the count, the dot product, the conditional reads and the final write. -/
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

namespace Router
open Rings.Pilot.Route
open Runner
open Runner.Product (Pairs)

theorem Result.move {f g : Nat → Nat → Bool} {r : Machine} {k : Nat}
    (h : Result f r k) (e : ∀d i,i≤36 → g d i=f d i) : Result g r k := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  all_goals simp only [e _ 33 (by decide),e _ 34 (by decide),e _ 35 (by decide),e _ 36 (by decide)]
  all_goals first | exact h.address | exact h.product | exact h.access | exact h.first |
    exact h.second | exact h.branch | exact h.write

theorem sameRay (r : Machine) (w : List Bool) (v : Pairs) (t : Nat) (i : Int)
    (l : -↑(ray v.length)-36≤i) :
    Ruler.frame (row r w v) t i=Ruler.frame (raw r w v) t i := by
  apply Ruler.same (a:= -↑(ray v.length)-36) _ t _ l
  intro j h
  rw [row,if_neg (by omega)]

/-- The old count has a raw zero test, the updated count determines a
permutation of two reads, and a third register consumes the result. -/
theorem compute (r : Machine) (w : List Bool) (v : Pairs) :
    let x := row r w v
    let b := Wall.boot (span w.length)
    (∀j≤w.count true,Ruler.frame x (b+(1019+29*j)) (-1494)=decide (j=w.count true)) ∧
    Result (observe x (stamp w.length v.length) (ray v.length)) r (w.count true+Product.dot v) := by
  obtain ⟨p,q⟩ := launch r w v
  constructor
  · intro j l
    rw [sameRay _ _ _ _ _ (by unfold ray;omega)]
    exact p j l
  apply (execute q).move
  intro d i l
  rw [observe,observe,Nat.zero_add,←Ruler.add,sameRay _ _ _ _ _ (by omega)]

theorem report (r : Machine) (w : List Bool) (v : Pairs) :
    let x := row r w v
    let t := stamp w.length v.length+481
    run x t (-↑(ray v.length)-35+↑t)=
      !(r.v ^^ (decide (w.count true+Product.dot v≠0) && (r.u ^^ r.g))) := by
  have h := (compute r w v).2
  have z := h.write
  rw [h.first,Bool.not_not] at z
  by_cases l : w.count true+Product.dot v=0
  · simp only [l,decide_false,Bool.false_and] at z ⊢
    exact z
  rw [if_neg l] at z
  exact z

end Router

end Rule30.Succinct.Charge.Check.Switching
