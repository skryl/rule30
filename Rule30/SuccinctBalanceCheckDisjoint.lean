import Rule30.SuccinctBalanceCheckScroll
import Rule30.LampStopCarrier29RimQuarterDuetBridgeRouteRunnerCheckerPortIsolate

/-! Every literal of an arbitrarily long dot-product instruction list affects only its own 763-site interval. -/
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


variable {s t : RingScan.Tape} {a k i : Nat} {v z : Pairs}

theorem chargeLaw (h : (a+k)%29=0)
    (g : 481≤i → clocked (4+a) (k+344) s (i-481)=clocked (4+a) (k+344) t (i-481)) :
    clocked a k (Rings.Pilot.Route.line 1 s) i=clocked a k (Rings.Pilot.Route.line 1 t) i := by
  by_cases l : i<481
  · have u : Agree (Rings.Pilot.Route.line 1 s) (Rings.Pilot.Route.line 1 t) 481 :=
      fun _ e => (if_pos e).trans (if_pos e).symm
    exact u.undo _ _ l
  have b := g (by omega)
  rw [←tile Product.usePass h s 344,←tile Product.usePass h t 344] at b
  simpa only [drop,Nat.add_sub_of_le (Nat.le_of_not_lt l)] using b

def Match (v z : Pairs) (i : Nat) :=
  (∀j : Nat, 3533*j≤i → i<3533*j+763 → v[j]?.map Prod.fst=z[j]?.map Prod.fst) ∧
  (∀j : Nat, 3533*j+1526≤i → i<3533*j+2289 → v[j]?.map Prod.snd=z[j]?.map Prod.snd)

theorem tailMatch {p q : Bool × Bool} (h : Match (p::v) (q::z) i) (l : 3533≤i) :
    Match v z (i-3533) := by
  constructor
  · intro j a b
    simpa only [List.getElem?_cons_succ] using h.1 (j+1) (by omega) (by omega)
  intro j a b
  simpa only [List.getElem?_cons_succ] using h.2 (j+1) (by omega) (by omega)

theorem localPair (h : (a+k)%29=0) (e : v.length=z.length) (f : Match v z i) (s : RingScan.Tape) :
    clocked a k (Feedback.load (Product.ops v) s) i=
    clocked a k (Feedback.load (Product.ops z) s) i := by
  induction v generalizing z a k i with
  | nil => have := List.length_eq_zero_iff.mp e.symm;subst z;rfl
  | cons x v ih =>
    cases z with
    | nil => simp at e
    | cons y z =>
      rcases x with ⟨p,q⟩
      rcases y with ⟨p',q'⟩
      simp only [Product.ops,Feedback.load,Feedback.cell]
      apply writeLaw h
      · intro l
        have u := f.1 0 (by omega) (by omega)
        simpa using u
      intro l
      apply writeLaw (by omega) _ _ (fun _ => rfl)
      intro r
      apply writeLaw (by omega)
      · intro u
        have g := f.2 0 (by omega) (by omega)
        simpa using g
      intro m
      apply chargeLaw (by omega)
      intro n
      apply writeLaw (by omega) _ _ (fun _ => rfl)
      intro d
      rw [show i-763-763-763-481-763=i-3533 by omega]
      exact ih (by omega) (by simpa using e) (tailMatch f (by omega))

end Router.Scroll

end Rule30.Succinct.Charge.Check.Switching
