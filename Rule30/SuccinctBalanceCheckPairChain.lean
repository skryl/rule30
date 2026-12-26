import Rule30.SuccinctBalanceCheckPairText

/-! Concatenate two-input operations with a fixed western stream shared between all four input states. -/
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

def stream (z : List Nat) (i : Nat) := letter (z[i]?.getD 1)

def feeds (x : Row) (a : Int) (z : List Nat) :=
  ∀i,∀l : i<z.length,Script.First (run x (2*i)) (a-↑i-6) z[i].testBit 3

variable {x : Row} {a : Int} {v r d n : Nat} {z : List Nat}

theorem gives (s : Script.First x (a-6) (Script.sheet (stream z) 0) (3*z.length))
    (h : z.all faithful=true) : feeds x a z := by
  intro i l
  have f := (List.all_eq_true.mp h) z[i] (List.getElem_mem l)
  simp only [faithful,Bool.and_eq_true,beq_iff_eq] at f
  have p := Script.labels (s:=stream z) s l
  rw [stream,List.getElem?_eq_getElem l,Option.getD_some] at p
  intro j q
  rw [show a-↑i-6=a-6-↑i by omega]
  rcases (by omega : j=0 ∨ j=1 ∨ j=2) with rfl|rfl|rfl
  · rw [Int.natCast_zero,Int.sub_zero,p.1,f.1.1]
  · exact p.2.1.trans f.1.2
  exact p.2.2.trans f.2

theorem steps (s : Script.First x a v.testBit 6) (h : validSteps r z v=true)
    (p : feeds x a z) :
    Script.First (run x (2*z.length)) (a-↑z.length) r.testBit 6 := by
  induction z generalizing x a v with
  | nil =>
    simp only [validSteps,beq_iff_eq] at h
    simpa [run,h] using s
  | cons d z ih =>
    simp only [validSteps,Bool.and_eq_true,decide_eq_true_eq] at h
    have g : Script.First x (a-6) d.testBit 3 := by
      simpa [run] using p 0 (by simp)
    rw [List.length_cons,show 2*(z.length+1)=2+2*z.length by omega,
      run_add,show a-↑(z.length+1:Nat)=a-1-↑z.length by omega]
    apply ih (turn h.1.1 h.1.2 s g) h.2
    intro i l
    rw [←run_add,show 2+2*i=2*(i+1) by omega,
      show a-1-↑i-6=a-↑(i+1:Nat)-6 by omega]
    exact p (i+1) (by simp [l])

theorem append {p q : List Nat} (u : validSteps d p v=true)
    (e : validSteps r q d=true) : validSteps r (p++q) v=true := by
  induction p generalizing v with
  | nil => simp only [validSteps,beq_iff_eq] at u;subst v;exact e
  | cons t p ih =>
    simp only [List.cons_append,validSteps,Bool.and_eq_true] at u ⊢
    exact ⟨u.1,ih u.2⟩

abbrev Program := List (Fin 16)
def code (z : Program) := z.flatMap (fun g => text g.val)
def eval (a b : Bool) : Program → Bool × Bool
  | [] => (a,b)
  | g::p => eval (out g.val a b) (keep g.val && b) p

theorem program (a b : Bool) (z : Program) :
    (code z).all faithful=true ∧
    validSteps (pairCode (eval a b z).1 (eval a b z).2) (code z) (pairCode a b)=true := by
  induction z generalizing a b with
  | nil => simp [eval,code,validSteps]
  | cons g z ih =>
    obtain ⟨s,r⟩ := ih (out g.val a b) (keep g.val && b)
    obtain ⟨_,l,h⟩ := actions g a b
    rw [eval,show code (g::z)=text g.val++code z by simp [code],List.all_append,l,s]
    exact ⟨rfl,append h r⟩

end PairGate
end Router.Scroll

end Rule30.Succinct.Charge.Check.Switching
