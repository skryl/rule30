import Rule30.ForwardLoomBraidTrioPeriod
import Rule30.TwoFiveDevice

/-! Lane certificates for variable packet widths and prepared controls.
Both checks use the scalar Rule 30 reflection from Trio. -/
namespace Rule30.CyclicScan.Twin
open ForwardLoom.Braid
open Routing (Op)
open Routing.Op (LeftEq Pins readied)
open Trio (Holds stored)
open Packet (agree evolve)
open Plan.Packed (join)
set_option Elab.async false

def check (o : Op) (n m u v k : Nat) : Bool :=
  let L := 2^k
  agree (L*m) (Trio.laneRun L
    (join L o.width (Trio.flat L o.bits o.width)
      (join L n (Trio.flat L u n) (Trio.free L k))) o.ticks)
    (Trio.flat L v m)

theorem tested {o : Op} {n m u v k : Nat} (size : o.width+(n+k)-2*o.ticks=m)
    (c : check o n m u v k=true) (j : Fin (2^k)) :
    Relay.test o n m u v j.val=true := by
  have h := Trio.after (Trio.append j.isLt (Trio.broadcast j.isLt (n:=o.width) (x:=o.bits))
    (Trio.append j.isLt (Trio.broadcast j.isLt (n:=n) (x:=u)) (Trio.choices j.isLt (k:=k)))) o.ticks
  rw [size] at h
  exact Trio.reflect j.isLt h c

def shield (o : Op) (a : Nat) : Bool :=
  let L := 2^o.reach
  agree (L*o.reach) (Trio.laneRun L
    (join L o.extra (Trio.flat L a o.extra)
      (join L o.width (Trio.flat L o.bits o.width) (Trio.free L o.reach))) o.cut)
    (Trio.flat L (evolve (join 1 o.extra a o.bits) o.cut) o.reach)

theorem protectedOp {o : Op} (l : o.cut≤o.ticks) (u : o.width≤2*o.cut)
    (c : ∀a : Fin (2^o.extra), shield o a.val=true) : o.Safe := by
  refine ⟨l,u,?_⟩
  intro a b
  have h := Trio.after (Trio.append b.isLt (Trio.broadcast b.isLt (n:=o.extra) (x:=a.val))
    (Trio.append b.isLt (Trio.broadcast b.isLt (n:=o.width) (x:=o.bits))
      (Trio.choices b.isLt (k:=o.reach)))) o.cut
  rw [show o.extra+(o.width+o.reach)-2*o.cut=o.reach by unfold Op.extra;omega] at h
  exact Trio.reflect b.isLt h (c a)

def after (x : Row) (t : Nat) (j : Int) := view (run x t) j

theorem combine (x : Row) (s t : Nat) (i j : Int) :
    after (after x s i) t j=after x (s+t) (i+j) := by
  funext k
  rw [after,after,after,view_run,view,view,view,←run_add,Int.add_assoc]

theorem turn (o : Op) (x : Row) (z : Int) (h : (o.ticks:Int)-o.width=z) :
    o.turn x=after x o.ticks z := by
  funext i
  rw [Op.turn,after,view]
  congr 1
  omega

end Rule30.CyclicScan.Twin
