import Rule30.SuccinctBalanceCheckRelay
import Rule30.LampStopCarrier29RimQuarterDuetBridgeRouteRunnerCheckerTrack

/-! An executable cell checker for the two possible orderings of the computed pulse and a four-instruction program. -/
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
namespace Router.Series
open Rings.Pilot.Route hiding right
open Runner.Product (Pairs dot)
open Selector
open Grid.Revisit.Visit.Quad.Pulse.Beat.Toggle (Shows)
open LampStop.Carrier29 hiding start

def quietWave (f : Nat) := (List.range f).map fun i => turn (453+i)

def field (p : Nat) (b : Bool) (f : Nat) :=
  if b then
    let z := Rings.advance (quietWave f) p
    (z, (2^53-1) ^^^ z)
  else evolve (Growth.Range.pack (Rings.advance (Runner.Product.Checker.active false) p) 51) (f-5)

def read (p : Nat) (b : Bool) (f i : Nat) := Growth.Range.readCell (field p b f) i
def check (p : Nat) (b : Bool) (f i : Nat) (a : Bool) :=
  decide (5≤f ∧ f≤52 ∧ i<53) && (read p b f i == (a,!a))

def Faithful (x : Row) (n t p : Nat) (b : Bool) :=
  ∀f i a, check p b f i a=true → right x (t+f) (-↑n-↑i)=a

variable {x : Row} {n k f p : Nat}

theorem quietTrace (h : Output x n k) (u : k≠0) (l : f≤52) :
    Shows (Ruler.frame x 453) n (quietWave f) := by
  intro i e
  simp only [quietWave,List.length_map,List.length_range] at e
  simp only [quietWave,List.getElem_map,List.getElem_range]
  have a := (earliest k).2 u
  rw [Grid.Revisit.Visit.Quad.Pulse.Beat.Toggle.trit,←Ruler.add]
  exact h.quiet _ (by omega)

theorem contents (h : Output x n k) (l : 2≤n)
    (g : Rearm.West x n=Dial.prepared p.testBit) :
    Rings.Strip (Ruler.frame x 453) n (51+2) p := by
  have e := (earliest k).1
  have u := Rearm.release l (h.drive (t:=0) (r:=453) (by decide) (by omega))
    (s:=p.testBit) (by rw [Ruler.origin];exact g)
  rw [Ruler.origin,show (wave 453).length=453 by simp [wave]] at u
  intro i _
  exact congrFun u i

theorem accurate (h : Output x n k) (g : Rings.Strip (Ruler.frame x 453) n (51+2) p) :
    Faithful x n 453 p (decide (k≠0)) := by
  intro f i a e
  rw [check,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at e
  obtain ⟨⟨l,u,v⟩,e⟩ := e
  have c (x : Row) (s : Nat) : Ruler.frame x s=right x s := by unfold right;rfl
  by_cases d : k=0
  · subst k
    have s := h.active
    rw [show Runner.Product.Checker.date 0=453 by decide,
      show Runner.Product.Checker.low 0=false by decide] at s
    have z := g.apply s
    rw [←Ruler.add,show (Runner.Product.Checker.active false).length=5 by decide] at z
    have b := extract (fromStrip (m:=51) z) (f-5) i v a e
    rw [c,←add,show 453+5+(f-5)=453+f by omega] at b
    exact b
  rw [decide_eq_true d] at e
  have z := g.apply (quietTrace h d u)
  rw [←Ruler.add,show (quietWave f).length=f by simp [quietWave]] at z
  have w : Ruler.frame x (453+f) (-↑(n+i:Nat))=(Rings.advance (quietWave f) p).testBit i := z i v
  rw [c,show (-↑(n+i:Nat):Int)= -↑n-↑i by omega] at w
  exact w.trans (congrArg Prod.fst e)

end Router.Series

end Rule30.Succinct.Charge.Check.Switching
