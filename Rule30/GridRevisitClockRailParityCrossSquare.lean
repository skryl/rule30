import Rule30.BobbinRelayRailTwinStageRaceOpposedPhysical
import Rule30.GridRevisitClockRailParityCrossInput

/-!
For every N the same western gate accepts all (u,v) in [0,N]².
Both operands have unit spacing. The first has an N-dependent
offset. The inverse phase is affine on the square and does not
require evaluating the zero predicate.
-/
namespace Rule30.Grid.Revisit.ClockRail.Parity.Cross
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Race Growth
open Shadow.Control
open Counter (Window)
open Guard.Stable (segment)
set_option maxHeartbeats 4400000
set_option maxRecDepth 7000
set_option Elab.async false
open Opposed (Joint)

namespace Square

def k (u v : Nat) := 50*(u+v)
def m (N u v : Nat) := 41*(2*N-u-v)
def trim (N u v : Nat) := 2460*N+10-80*u-81*v
def high (N u : Nat) := 15498*N+67+u
def cut (N u v : Nat) := Opposed.cut (k u v) (m N u v)
def reference (N u v : Nat) :=
  passes (Opposed.east false true (k u v)) (15*trim N u v)
def input (N u v : Nat) (s : Tape) := prepare (reference N u v) (cut N u v) s
def config (N u v : Nat) (s : Tape) :=
  Opposed.shift (RingScan.row (input N u v s)) (cut N u v+520)

variable {N u v : Nat}

theorem large (N u v : Nat) : 2≤cut N u v := Opposed.large _ _

theorem common (N u v : Nat) (s : Tape) (r : Nat) :
    config N u v s (-↑r)=wire s r := by
  rw [config,Opposed.shift,RingScan.row,if_neg (by omega),
    show (-(-↑r-↑(cut N u v+520:Nat):Int)).toNat=cut N u v+520+r by omega]
  have e : drop (input N u v s) (cut N u v+520)=wire s := Rec.tail _ _ _
  exact congrFun e r

theorem counts (p : u≤N) (q : v≤N) :
    Joint (reference N u v) (cut N u v) (high N u) v false := by
  have a : Turn.front false (k u v) (m N u v)+trim N u v=high N u := by
    simp [Turn.front,Turn.speed,k,m,trim,high]
    omega
  have b : Turn.back true (k u v) (m N u v)=trim N u v+v := by
    simp [Turn.back,Stage.rate,k,m,trim]
    omega
  have h := Opposed.move (Turn.always false true (k u v) (m N u v))
    (r:=trim N u v) (by rw [b];omega)
  rw [a,b,Nat.add_sub_cancel_left] at h
  exact h

theorem register (p : u≤N) (q : v≤N) (s : Tape) :
    let x := input N u v s
    Primed (steps x 541) (cut N u v+665) pulse (15*high N u) (Turn.lead (v != 0)) ∧
    drop (steps x 541) (cut N u v+665)=s :=
  prepared (large N u v) (by unfold high;omega) (counts p q) s

theorem increment (p : u≤N) (q : v≤N) (s : Tape) :
    let x := input N u v (Guard.tail false s)
    Primed (steps x 1036) (cut N u v+1378) pulse
      (15*high N (u+(v != 0).toNat)) (Turn.lead (v != 0)) ∧
    drop (steps x 1036) (cut N u v+1378)=s := by
  obtain ⟨a,b,d⟩ := installed (large N u v) (counts p q) (Guard.tail false s)
  have z := add (large N u v) (by unfold high;omega) a b d
  rw [show high N u+(v != 0).toNat=high N (u+(v != 0).toNat) by unfold high;omega] at z
  exact z

end Square

end Rule30.Grid.Revisit.ClockRail.Parity.Cross
