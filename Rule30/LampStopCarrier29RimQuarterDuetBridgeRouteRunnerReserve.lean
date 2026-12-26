import Rule30.LampStopCarrier29RimQuarterDuetBridgeRouteRunnerAdd
import Rule30.LampStopCarrier29RimQuarterDuetBridgeRouteRunnerInfinite

/-! Fixed debit stock returns the whole residual.
The valid-prefix condition is explicit. This is a clocked zero read. -/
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
set_option maxRecDepth 1900
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 8192

namespace Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner
namespace Product
open Rearm (Machine West)

variable {s t : RingScan.Tape} {u : List Op} {m d k n : Nat} {x : Row}

theorem localDebit (e : Agree s t m) (u : List Op) (d : Nat) :
    Agree (debit u d s) (debit u d t) (width u+m) := by
  have c := e.undo (Rearm.carrier 0 (29*d))
  have b : Agree (Feedback.close _) (Feedback.close _) (199+m) :=
    c.prep Pair.Op.release.start 199 (Rearm.carrier 1 144)
  have w := Feedback.loadLocal b u
  have f := w.prep (Pilot.plate true) 645 (Rearm.carrier 5 488)
  have g := (f.prep (Carrier29.word false 5) 715 (Rearm.carrier 10 976)).join
    (Carrier29.word false 0).testBit 715
  rw [show 715+(715+(645+(rays u+(199+m))))=width u+m by unfold width;omega] at g
  exact g

def copiesOf (u : List Op) (d : Nat) : Nat → RingScan.Tape
  | 0 => fun _ => false
  | j+1 => debit u d (copiesOf u d j)

def supply (u : List Op) (d : Nat) : RingScan.Tape := fun i => copiesOf u d (i+1) i

theorem stable (u : List Op) (d i j : Nat) (h : i≤j) :
    Agree (copiesOf u d i) (copiesOf u d j) i := by
  induction i generalizing j with
  | zero => intro _ e;omega
  | succ i ih =>
    cases j with
    | zero => omega
    | succ j =>
      intro k e
      exact localDebit (ih j (by omega)) u d k (by unfold width;omega)

theorem returnTape (u : List Op) (d : Nat) :
    supply u d=debit u d (supply u d) := by
  funext i
  have h : Agree (copiesOf u d i) (supply u d) i := by
    intro j l
    exact (stable u d (j+1) i (by omega) j (by omega)).symm
  exact localDebit h u d i (by unfold width;omega)

theorem decrease (a : Nat) (e : d=cost u true+a)
    (h : Machine x n k (supply u d)) (j : Nat) (l : a*j≤k) :
    Machine (frame x ((time u+29*d)*j)) (n+width u*j) (k-a*j) (supply u d) := by
  induction j with
  | zero => simp [Ruler.origin];exact h
  | succ j ih =>
    rw [Nat.mul_succ] at l
    have w := ih (by omega)
    rw [returnTape u d] at w
    have y := (subtract w (by omega)).2
    rw [Nat.mul_succ,Nat.mul_succ,Nat.mul_succ,←Nat.add_assoc n,Ruler.add,
      show k-(a*j+a)=k-a*j+cost u true-d by omega]
    exact y

theorem zeroAt (a : Nat) (e : d=cost u true+a) (f : time u+29*d=width u)
    (h : Machine x n k (supply u d)) (j : Nat) (l : a*j≤k) :
    run x (width u*j+1019) (1019-↑(n+1492:Nat))=decide (a*j=k) := by
  have w := decrease a e h j l
  rw [returnTape u d,f] at w
  have y := (update (u:=u) (s:=Rearm.preload (Rearm.carrier 0 (29*d)) (supply u d)) w).1
    0 (Nat.zero_le _)
  rw [Nat.mul_zero,Nat.add_zero,←Ruler.add,Ruler.frame,
    show (-↑(n+width u*j+1492:Nat):Int)+↑(width u*j+1019:Nat)=1019-↑(n+1492:Nat) by omega,
    show decide (0=k-a*j)=decide (a*j=k) by rw [decide_eq_decide];omega] at y
  exact y

theorem periodic {q : Nat} (f : time u+29*d=width u)
    (h : Machine (frame x q) n k (supply u d)) (l : d≤k+cost u true) :
    Diagonal.Packets.Spatial.Repeats x (-↑(n+width u:Nat)) (2^(2*(q+width u))) := by
  have c := h
  rw [returnTape u d] at c
  have y := (subtract c l).2
  rw [f,←Ruler.add] at y
  have z : 0<width u := by unfold width;omega
  apply Diagonal.Packets.Spatial.Determined.repeats
  apply Diagonal.Packets.Spatial.determines (d:=width u) (s:=q) (by omega) (by omega)
  intro i b
  have v := congrFun (y.west.trans h.west.symm) (-i-↑(n+width u:Nat)).toNat
  change frame x (q+width u) (-↑(n+width u+(-i-↑(n+width u:Nat)).toNat:Nat))=
    frame x q (-↑(n+(-i-↑(n+width u:Nat)).toNat:Nat)) at v
  rw [show (-↑(n+width u+(-i-↑(n+width u:Nat)).toNat:Nat):Int)=i by omega,
    show (-↑(n+(-i-↑(n+width u:Nat)).toNat:Nat):Int)=i+↑(width u) by omega] at v
  exact v

end Product

end Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner
end Rule30.LampStop.Carrier29.Rim
