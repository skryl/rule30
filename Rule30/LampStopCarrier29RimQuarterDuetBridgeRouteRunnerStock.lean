import Rule30.LampStopCarrier29RimQuarterDuetBridgeRouteRunnerProgram

/-! Fixed point of a charged program installer.
Every finite prefix stabilizes after enough copies. No state or count
of the running machine enters the construction. -/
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
set_option maxRecDepth 1800
set_option maxHeartbeats 850000
set_option exponentiation.threshold 8192

namespace Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner
namespace Feedback

variable {s t : RingScan.Tape} {m : Nat}

theorem cellLocal (e : Agree s t m) (o : Op) :
    Agree (cell o s) (cell o t) (o.span+m) := by
  cases o with
  | write b => exact e.prep _ _ _
  | charge => exact e.prep _ _ _

theorem loadLocal (e : Agree s t m) (u : List Op) :
    Agree (load u s) (load u t) (rays u+m) := by
  induction u with
  | nil => rw [rays,Nat.zero_add];exact e
  | cons b u ih => rw [rays,Nat.add_assoc];exact cellLocal ih b

theorem acceptLocal (e : Agree s t m) (d : Test) :
    Agree (accept d s) (accept d t) (d.width+m) := by
  have z := ((e.prep Bridge.plate 199 Bridge.lead).sensor d.mode).mounted d.mode
  rw [show 9717+(11+(199+m))=9927+m by omega] at z
  cases d with
  | any => rw [show Test.any.width=9927 by decide];exact z
  | twice =>
    rw [show Test.twice.width+m=715+(9927+m) by
      rw [show Test.twice.width=10642 by decide];omega]
    exact z.add true

theorem blockLocal (e : Agree s t m) (b : Block) :
    Agree (b.install s) (b.install t) (b.span+m) := by
  have c : Agree (close s) (close t) (199+m) := e.prep _ _ _
  rw [Block.span,Nat.add_assoc,Nat.add_assoc]
  exact acceptLocal (loadLocal c _) _

theorem localProgram (e : Agree s t m) (p : Program) :
    Agree (install p s) (install p t) (size p+m) := by
  induction p with
  | nil => rw [size,Nat.zero_add];exact e
  | cons b p ih => rw [size,Nat.add_assoc];exact blockLocal ih b

theorem margin (b : Block) : b.time<b.span := by
  have h (u : List Op) : ticks u≤rays u := by
    induction u with
    | nil => exact Nat.le_refl _
    | cons o u ih =>
      have : o.base<o.span := by cases o <;> decide +revert
      rw [ticks,rays];omega
  have e : b.test.duration<b.test.width := by cases b.test <;> decide
  have g := h b.ops
  unfold Block.time Block.span
  omega

theorem grows {p : Program} (h : p≠[]) : duration p<size p := by
  induction p with
  | nil => contradiction
  | cons b p ih =>
    rw [duration,size]
    have e := margin b
    by_cases y : p=[]
    · subst p;rw [duration,size];omega
    have := ih y;omega

def finite (p : Program) : Nat → RingScan.Tape → RingScan.Tape
  | 0,s => s
  | j+1,s => install p (finite p j s)

def stock (p : Program) : RingScan.Tape := fun i => finite p (i+1) (fun _ => false) i

theorem stable (p : Program) (s t : RingScan.Tape) (j k : Nat) (l : j≤k) :
    Agree (finite p j s) (finite p k t) (size p*j) := by
  induction j generalizing k with
  | zero => intro i h;rw [Nat.mul_zero] at h;omega
  | succ j ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [Nat.mul_succ,Nat.add_comm (size p*j)]
      exact localProgram (ih k (by omega)) p

theorem enough (p : Program) (g : p≠[]) (s : RingScan.Tape) (j : Nat) :
    Agree (finite p j s) (stock p) (size p*j) := by
  intro i h
  by_cases l : j≤i+1
  · exact stable p _ _ _ _ l i h
  have e := grows g
  have u := Nat.mul_le_mul_right (i+1) (by omega : 1≤size p)
  rw [Nat.one_mul] at u
  exact (stable p _ _ (i+1) j (by omega) i (by omega)).symm

theorem replenish {p : Program} (g : p≠[]) : stock p=install p (stock p) := by
  funext i
  have e := grows g
  have u := Nat.mul_le_mul_right i (by omega : 1≤size p)
  rw [Nat.one_mul] at u
  exact localProgram (enough p g (fun _ => false) i) p i (by omega)

end Feedback

end Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner
end Rule30.LampStop.Carrier29.Rim
