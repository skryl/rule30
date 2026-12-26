import Rule30.SuccinctBalanceCheckVisits

/-! Transport the actual running selector up to the pulse of any compatible count source at any depth. -/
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
open LampStop.Carrier29 hiding start
open Grid.Revisit.Visit.Quad.Pulse.Beat.Toggle (Shows)
variable {x : Row} {r : Machine} {n t k : Nat}

structure Panel (x : Row) (n k : Nat) (r : Machine) : Prop where
  length : 2≤n
  pulse : Output x n k
  pin : Rearm.West x n=load (program r)

theorem ordinary {j : Nat} (l : j<Rings.Pilot.Route.Runner.Product.Checker.date k) (h : Panel x n k r) :
    right x j (-↑n+1)=decide (j%2=0) ∧ (right x j (-↑n+1) || right x j (-↑n+2))=true := by
  have p := h.pulse.quiet j l
  have e : right x j=Ruler.frame x j := by unfold right;rfl
  rw [Grid.Revisit.Visit.Quad.Pulse.Beat.Toggle.trit,←e] at p
  rw [show (2:Int)-↑n= -↑n+2 by omega,show (1:Int)-↑n= -↑n+1 by omega] at p
  cases u : right x j (-↑n+1) <;> cases v : right x j (-↑n+2) <;>
    rw [u,v,turn] at p <;> split at p <;> first | contradiction | simp_all

theorem panelHistory (h : Panel x n k r) (l : t≤Rings.Pilot.Route.Runner.Product.Checker.date k) (i : Int) (e : i≤ -2) :
    right x t (-↑n+2+i)=right (program r) (1+t) i := by
  have a : Selector.Holds (program r) false false false true false := Selector.trim (ready r)
  induction t generalizing i with
  | zero =>
    have u := congrFun h.pin (-i-2).toNat
    change x (-↑(n+(-i-2).toNat:Nat))=load (program r) (-i-2).toNat at u
    rw [load,show (-↑(n+(-i-2).toNat:Nat):Int)= -↑n+2+i by omega,
      show (-2:Int)-↑(-i-2).toNat=i by omega] at u
    rw [start,Nat.add_zero]
    exact u
  | succ t ih =>
    have d : t≤Rings.Pilot.Route.Runner.Product.Checker.date k := by omega
    obtain ⟨u,v⟩ := ordinary (j:=t) (by omega) h
    rw [←Nat.add_assoc,advance,advance,ih d i e,
      show -↑n+2+i+1=(-↑n:Int)+2+(i+1) by omega,
      show -↑n+2+i+2=(-↑n:Int)+2+(i+2) by omega]
    by_cases z : i= -2
    · subst i
      rw [show (-2:Int)+2=0 by decide,a.beacon (1+t),Bool.or_true,
        show (-↑n:Int)+2+(-2+1)= -↑n+1 by omega,show (-↑n:Int)+2+0= -↑n+2 by omega,v]
    rw [ih d (i+1) (by omega)]
    by_cases q : i= -3
    · subst i
      rw [show (-3:Int)+2= -1 by decide,show (-↑n:Int)+2+ -1= -↑n+1 by omega,
        u,alternate a.beacon (neighbor a)]
    rw [ih d (i+2) (by omega)]

end Router

end Rule30.Succinct.Charge.Check.Switching
