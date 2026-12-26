import Rule30.LampStopCarrier29RimQuarterDuetBridgeRouteRunnerCheckerRate

/-! The low-bit command is an AND computed once.
Its measured physical value controls the entire run of charges.
No instruction choice depends on an earlier magnitude. -/
namespace Rule30.LampStop.Carrier29.Rim
open RingScan Carry
open Ruler (frame)
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel
open Grid.Revisit.Visit
open Quad.Pulse.Beat.Toggle (trit Shows)
open Quad.Pulse.Beat.Toggle.Meet

set_option Elab.async false
set_option maxRecDepth 3400
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 8192

namespace Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner
namespace Product.Checker
open Rearm (West Machine)
namespace Dial
variable {x : Row} {n i k m t : Nat} {p q : Bool} {s : RingScan.Tape}

def charges (r : Nat) := List.replicate r Op.charge
def group (i : Nat) (p q : Bool) := Product.lead p q ++ [.write true,.write true] ++ charges (weight i)
def width (i : Nat) := 6852+481*weight i
def time (i : Nat) := 5046+344*weight i

theorem chargeCount (r : Nat) (a : Bool) :
    cost (charges r) a=r*a.toNat ∧ rays (charges r)=481*r ∧ ticks (charges r)=344*r := by
  induction r with
  | zero => simp [charges,cost,rays,ticks]
  | succ r ih =>
    rw [show charges (r+1)=Op.charge::charges r by simp [charges,List.replicate_succ],
      cost,rays,ticks,Op.base,Op.span,Op.add,Op.output,ih.1,ih.2.1,ih.2.2,
      Nat.succ_mul,Nat.mul_succ,Nat.mul_succ]
    omega

theorem price (i : Nat) (p q : Bool) :
    cost (group i p q) true=weight i*(p&&q).toNat ∧
    Product.time (group i p q)=time i ∧ Product.width (group i p q)=width i := by
  obtain ⟨h,r,t⟩ := chargeCount (weight i) (p&&q)
  simp only [group,Product.lead,Product.time,Product.width,List.cons_append,List.nil_append,
    time,width,ticks,rays,Op.base,Op.span,Op.add,Op.output,cost,r,t,Nat.zero_add]
  exact ⟨by cases p <;> cases q <;> exact h,by omega,by omega⟩

theorem detect (h : Machine x n k (install (group i p q) s)) (l : t≤k) :
    flag x n t=decide (t=k) ∧
    nand x n t=(flag x n t && !(p&&q)) ∧
    both x n t=(flag x n t && (p&&q)) := by
  have b := (update h).1 t l
  change flag x n t=_ at b
  let v := Op.write true :: Op.write true :: charges (weight i)
  have y : Live (frame x 3756) (n+5127) k (p&&q) (Feedback.load v (Feedback.close s)) := by
    have z := partialRun (u:=Product.lead p q) (v:=v) (s:=s) h
    rw [show eval (Product.lead p q) true=(p&&q) by cases p <;> cases q <;> decide,
      show rays (Product.lead p q)=3052 by simp [Product.lead,rays,Op.span],Nat.add_assoc n,
      show ticks (Product.lead p q)=2292 by simp [Product.lead,ticks,Op.base]] at z
    exact z
  have g := Product.sample y l
  have f := Product.sample y.flip l
  rw [←Ruler.add] at g
  rw [←Ruler.add,←Ruler.add,←Nat.add_assoc,Nat.add_assoc n,Bool.not_not] at f
  rw [b]
  exact ⟨rfl,g,f⟩

theorem launch (h : Machine x n (budget i m) (install (group i p q) s)) :
    both x n (budget i m)=(p&&q) ∧
    Machine (frame x (time i)) (n+width i) (sum i m (both x n (budget i m))) s := by
  obtain ⟨e,_,d⟩ := detect h (Nat.le_refl _)
  rw [d,e,decide_eq_true rfl,Bool.true_and]
  have z := (update h).2
  obtain ⟨a,b,c⟩ := price i p q
  rw [a,b,c] at z
  exact ⟨rfl,z⟩
end Dial
end Product.Checker

end Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner
end Rule30.LampStop.Carrier29.Rim
