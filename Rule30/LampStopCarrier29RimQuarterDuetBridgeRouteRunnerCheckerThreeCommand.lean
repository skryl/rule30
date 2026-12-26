import Rule30.LampStopCarrier29RimQuarterDuetBridgeRouteRunnerCheckerThree

/-! The same computed AND passes into 51 charge
operations. All three low bits and the control are exposed on one row.
The next Rule 30 step consumes the low two outputs and the control. -/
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
namespace Dial.ThreeBit
open Meter (strip)
variable {x : Row} {n m : Nat} {p q : Bool} {s : RingScan.Tape}

def ops (p q : Bool) := Product.lead p q ++ [.write true,.write true] ++ charges 51
def supply (p q : Bool) := install (ops p q) (source (prepared field))
def stamp (m : Nat) (a : Bool) := 24023+1624*m+1502*a.toNat

theorem plan (p q : Bool) :
    cost (ops p q) true=51*(p&&q).toNat ∧
    Product.time (ops p q)=22590 ∧ Product.width (ops p q)=31383 := by
  obtain ⟨h,r,t⟩ := chargeCount 51 (p&&q)
  simp only [ops,Product.lead,Product.time,Product.width,List.cons_append,List.nil_append,
    ticks,rays,Op.base,Op.span,Op.add,Op.output,cost,r,t,Nat.zero_add]
  exact ⟨by cases p <;> cases q <;> exact h,by decide,by decide⟩

theorem gated (h : Machine x n (56*m) (supply p q)) :
    both x n (56*m)=(p&&q) ∧
    Machine (frame x 22590) (n+31383) (k m (both x n (56*m))) (source (prepared field)) := by
  let v := Op.write true :: Op.write true :: charges 51
  have y := partialRun (u:=Product.lead p q) (v:=v) (s:=source (prepared field)) h
  rw [show eval (Product.lead p q) true=(p&&q) by cases p <;> cases q <;> decide,
    show rays (Product.lead p q)=3052 by simp [Product.lead,rays,Op.span],Nat.add_assoc n,
    show ticks (Product.lead p q)=2292 by simp [Product.lead,ticks,Op.base]] at y
  have f := Product.sample y.flip (Nat.le_refl _)
  rw [←Ruler.add,←Ruler.add,←Nat.add_assoc,Nat.add_assoc n,Bool.not_not,
    decide_eq_true rfl,Bool.true_and] at f
  have b : both x n (56*m)=(p&&q) := f
  have z := (update (u:=ops p q) (s:=source (prepared field)) h).2
  obtain ⟨u,v,w⟩ := plan p q
  rw [u,v,w] at z
  rw [b]
  exact ⟨rfl,z⟩

theorem transmitted (h : Machine x n (56*m) (supply p q)) :
    Strip (frame x (stamp m (p&&q))) (n+33402) 8 (result m (p&&q)) := by
  obtain ⟨b,z⟩ := gated h
  rw [b] at z
  obtain ⟨f,g⟩ := convert z
  have y := delivered f (by omega) g
  rw [←Ruler.add,←Ruler.add,(schedule _ _).2.2,
    show 22590+(976+(453+1624*m+1502*(p&&q).toNat+4))=stamp m (p&&q) by unfold stamp;omega,
    Nat.add_assoc n] at y
  exact y

theorem operation {a : Bool} (h : Strip x n 8 (result m a)) :
    let d := low (m+a.toNat)
    let e := upper (m+a.toNat)
    let f := third (m+a.toNat)
    strip x n 7=f ∧ strip x n 5=e ∧ strip x n 4=d ∧ strip x n 3=a ∧
    strip (frame x 1) n 5=(e ^^ (d || a)) := by
  have t := bits m a
  change ∀i<8,strip x n i=_ at h
  dsimp only
  rw [Meter.Packet.tick _ _ 3,h 7 (by decide),h 5 (by decide),h 4 (by decide),
    h 3 (by decide),t.1,t.2.1,t.2.2.1,t.2.2.2]
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩
end Dial.ThreeBit
end Product.Checker

end Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner
end Rule30.LampStop.Carrier29.Rim
