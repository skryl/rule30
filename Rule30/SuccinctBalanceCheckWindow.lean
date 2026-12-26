import Rule30.SuccinctBalanceCheckRouter
import Rule30.SuccinctBalanceCheckTrack

/-! Read any certified register output at the transition from quiet alternation to an actual pulse. -/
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
open Rings.Pilot.Route.Runner.Product hiding add
variable {x : Row} {r : Machine} {n t k : Nat}

theorem cell (h : Panel x n k r) (l : t≤Checker.date k) (i : Nat) (e : i≤36) :
    right x t (-↑n-↑i)=(Drive.walk r.data (1+t)).testBit (36-i) := by
  have s := Machine.live (ready r) 0
  rw [initial,Nat.mul_zero] at s
  have g := Drive.Suffix.after s (1+t) (36-i)
  rw [Nat.zero_add,same,show (-38:Int)+↑(36-i:Nat)= -2-↑i by omega] at g
  rw [show (-↑n:Int)-↑i= -↑n+2+(-2-↑i) by omega,panelHistory h l _ (by omega)]
  exact g

theorem earliest (k : Nat) : 453≤Checker.date k ∧ (k≠0 → 453+52≤Checker.date k) := by
  unfold Checker.date age
  by_cases e : k%2=1
  · rw [decide_eq_true e,show true.toNat=1 by decide];omega
  rw [decide_eq_false e,show false.toNat=0 by decide];omega

theorem strip (h : Panel x n k r) :
    Rings.Strip (Ruler.frame x 453) n (35+2) (input r) := by
  intro i hi
  change Ruler.frame x 453 (-↑(n+i:Nat))=_
  rw [input,pack_bit,decide_eq_true (show i<37 from hi),Bool.true_and,
    show (-↑(n+i:Nat):Int)= -↑n-↑i by omega]
  have g := cell h (earliest k).1 i (by omega)
  unfold right at g
  exact g

theorem out (h : Panel x n k r) {f i : Nat} {a b : Bool}
    (e : emit r f i a b=true) (l : 5≤f) (u : f≤52) (v : i≤36) :
    right x (453+f) (-↑n-↑i)=if k=0 then a else b := by
  rw [emit,Bool.and_eq_true,beq_iff_eq,beq_iff_eq] at e
  split
  next q =>
    subst k
    have s := h.pulse.active
    rw [show Checker.date 0=453 by decide,show Checker.low 0=false by decide] at s
    have z := (strip h).apply s
    rw [←Ruler.add,show (Checker.active false).length=5 by decide] at z
    have g := extract (fromStrip (m:=35) z) (f-5) i (by omega) a e.1
    have c (x : Row) (s : Nat) : Ruler.frame x s=right x s := by unfold right;rfl
    rw [c,←add,show 453+5+(f-5)=453+f by omega] at g
    exact g
  next q =>
    have d := (earliest k).2 q
    rw [cell h (by omega) i v,show 1+(453+f)=454+f by omega]
    exact e.2

end Router

end Rule30.Succinct.Charge.Check.Switching
