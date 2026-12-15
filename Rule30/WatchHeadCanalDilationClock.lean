import Rule30.WatchHeadCanalBarsDecode

/-! A dyadic change of strobe period on an ordinary Fast clock.
All raw header positions are preserved. The selected taps move
by the corresponding number of dyadic places. -/
namespace Rule30.SparseTag.Square.Dilation
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
open Rotor.Front.Pair.Compass.Queue.Flare
set_option maxRecDepth 4500

namespace Slow
variable (q : Clock) (k e : Nat)

def clock : Clock where
  x := q.x
  d := q.d
  P := q.P*2^k
  E := e
  B j := q.distance (k+j)
  H := q.fixed _
  L j := by
    rw [Nat.mul_assoc,←Nat.pow_add]
    exact (q.change (k+j)).1

theorem strobe (j : Nat) : (clock q k e).row j=q.row (2^k*j) := by
  rw [Clock.row,Clock.row]
  change Ruler.frame q.x (q.P*2^k*j)=_
  rw [Nat.mul_assoc]

theorem tap (j : Nat) : (clock q k e).tap j=q.tap (k+j) := by
  apply Rightmost.unique ((clock q k e).change j)
  rw [strobe,←Nat.pow_add]
  exact q.change _

theorem table (m : Nat) : (clock q k e).table m (clock q k e).x=q.table m q.x := by
  have a : q.P*2^k-1=q.P*(2^k-1)+(q.P-1) := by
    have := q.positive
    rw [Nat.mul_sub,Nat.mul_one]
    have h := Nat.le_mul_of_pos_right q.P (Nat.two_pow_pos k)
    omega
  unfold Clock.table
  congr 1
  funext i
  change Ruler.frame q.x (q.P*2^k-1) (q.d+1+↑i.val)=_
  rw [a,Ruler.add]
  exact Ruler.same (q.fixed (2^k-1)) _ _ (by omega)

theorem loaded {p : CTS.Program} (a : q.Loaded p) : (clock q k e).Loaded p :=
  (table q k e _).trans a

end Slow

variable (q : Clock) (d k e : Nat)

def image := Slow.clock (Offset.Advance.clock q d) k e

theorem shifted : (image q d k e).x=run q.x (q.P*d) := rfl

theorem located (j : Nat) :
    (image q d k e).tap j=q.tap (k+j)+↑(q.P*d) := by
  rw [image,Slow.tap,Offset.Advance.onRay];rfl

theorem allRays (j : Nat) (i : Int) :
    (image q d k e).row j i=q.row (d+2^k*j) (i-↑(q.P*d)) := by
  rw [image,Slow.strobe,Clock.row,q.add]
  exact Offset.Advance.frameAt q d (q.P*(2^k*j)) i

theorem header {p : CTS.Program} (a : q.Loaded p) : (image q d k e).Loaded p :=
  Slow.loaded _ k e (Offset.Advance.loaded q d a)

end Rule30.SparseTag.Square.Dilation
