import Rule30.LampStopCarrier29RimQuarterDuetBridgeRouteBranch

/-! A live Route header can be changed and charged repeatedly.
The phase of each operation depends only on earlier operation kinds,
even when a charge was conditional on an arriving bit. -/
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
set_option maxRecDepth 15000
set_option maxHeartbeats 110000000
set_option exponentiation.threshold 8192

namespace Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner

open Rearm (West)

inductive Op where
  | write (bit : Bool)
  | charge
  deriving DecidableEq, Repr

def Op.span : Op → Nat
  | .write _ => 763
  | .charge => 481

def Op.shift : Op → Nat
  | .write _ => 7
  | .charge => 4

def Op.base : Op → Nat
  | .write _ => 573
  | .charge => 344

def Op.output : Op → Bool → Bool
  | .write b,a => Logic.output a b
  | .charge,a => a

def Op.add : Op → Bool → Nat
  | .write _,_ => 0
  | .charge,a => a.toNat

def command (b : Bool) (p : Nat) := phaseAt (Logic.plate b) 0 (p%29)%2^763

def Op.word : Op → Nat → Nat
  | .write b,p => command b p
  | .charge,p => Pair.Op.use.word p

theorem commandCycle (b : Bool) : ∀p : Fin 29,
    phaseAt (command b p.val) p.val 29%2^763=command b p.val ∧
    phaseAt (command b p.val) p.val ((29-p.val)%29)%2^763=Logic.plate b := by
  cases b <;> decide +kernel

theorem commandEdge (b : Bool) : ∀p : Fin 29,∀i : Fin 29,
    tip (phaseAt (command b p.val) p.val i.val) 763=Carrier29.clock (p.val+7+i.val) := by
  cases b <;> decide +kernel

variable {x : Row} {n p t : Nat} {a b : Bool}

theorem regular (b : Bool) (p : Nat) :
    Pass (command b p) 763 (p%29) (p%29+7) := by
  have u := commandCycle b ⟨p%29,by omega⟩
  have v := commandEdge b ⟨p%29,by omega⟩
  have c : command b (p%29)=command b p := by rw [command,command,Nat.mod_mod]
  dsimp only at u v
  rw [c] at u v
  exact ⟨by decide,u.1,v⟩

theorem normalized {u : Nat} (f : Pair.Signal x n p t (some a)) (e : p%29=u%29) :
    Pair.Signal x n u t (some a) := by
  have := f.aligned
  refine ⟨by omega,?_,f.active⟩
  intro i l
  exact (f.prior i l).trans (clock_congr (by omega))

theorem writeAt (l : 2≤n) (f : Pair.Signal x n p t (some a))
    (w : Strip x n 763 (command b p)) :
    Pair.Signal x (n+763) (p+7) (t+573) (some (Logic.output a b)) := by
  have := f.aligned
  have u := (commandCycle b ⟨p%29,by omega⟩).2
  dsimp only at u
  rw [show command b (p%29)=command b p by rw [command,command,Nat.mod_mod],
    show (29-p%29)%29=t%29 by omega] at u
  exact normalized (Logic.gate l (normalized (u:=p%29) f (by omega)) w
    (regular _ _) u (by omega)) (by omega)

theorem runOp (d : Op) (l : 2≤n) (f : Pair.Signal x n p t (some a))
    (w : Strip x n d.span (d.word p)) :
    Pair.Signal x (n+d.span) (p+d.shift) (t+d.base+29*d.add a) (some (d.output a)) := by
  cases d with
  | write b => exact writeAt (b:=b) l f w
  | charge =>
    rw [Nat.add_assoc]
    exact Pair.useBit f l w

end Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner
end Rule30.LampStop.Carrier29.Rim
