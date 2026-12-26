import Rule30.LampStopCarrier29RimQuarterDuetBridgeRouteRunnerBalanceBit

/-! Four independently timed instructions per address.
The first two bits are program choices. Their complements close the
quartet with total charge two irrespective of both values. -/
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
set_option maxRecDepth 2900
set_option maxHeartbeats 1900000
set_option exponentiation.threshold 8192

namespace Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner
namespace Product.Balance.Quad
open Rearm (Machine West)
abbrev Plan := Nat → Bool × Bool

def run4 (a b : Bool) (s : RingScan.Tape) := cell a (cell b (cell (!a) (cell (!b) s)))
def stage (v : Plan) (i : Nat) := run4 (v i).1 (v i).2

def approx (v : Plan) (i : Nat) : Nat → RingScan.Tape
  | 0 => fun _ => false
  | j+1 => stage v i (approx v (i+1) j)
def feed (v : Plan) (i : Nat) : RingScan.Tape := fun j => approx v i (j+1) j

variable {v : Plan} {s t : RingScan.Tape} {n m k i j r d : Nat} {x : Row}

theorem local4 (e : Agree s t m) (v : Plan) (i : Nat) :
    Agree (stage v i s) (stage v i t) (29332+m) := by
  have h := cellLocal (cellLocal (cellLocal (cellLocal e (!(v i).2)) (!(v i).1)) (v i).2) (v i).1
  rw [←Nat.add_assoc,←Nat.add_assoc,←Nat.add_assoc] at h
  exact h

theorem stable (v : Plan) (i j r : Nat) (l : j≤r) :
    Agree (approx v i j) (approx v i r) j := by
  induction j generalizing r i with
  | zero => intro _ e;omega
  | succ j ih =>
    cases r with
    | zero => omega
    | succ r =>
      intro u e
      exact local4 (ih (i+1) r (by omega)) v i u (by omega)

theorem unfoldFeed (v : Plan) (i : Nat) : feed v i=stage v i (feed v (i+1)) := by
  funext j
  have h : Agree (approx v (i+1) j) (feed v (i+1)) j := by
    intro r l
    exact (stable v _ (r+1) j (by omega) r (by omega)).symm
  exact local4 h v i j (by omega)

theorem unique {f g : Nat → RingScan.Tape} (a : ∀i,f i=stage v i (f (i+1)))
    (c : ∀i,g i=stage v i (g (i+1))) (i : Nat) : f i=g i := by
  have y (j i : Nat) : Agree (f i) (g i) j := by
    induction j generalizing i with
    | zero => intro _ l;omega
    | succ j ih =>
      intro r l
      rw [a i,c i]
      exact local4 (ih (i+1)) v i r (by omega)
  funext r
  exact y (r+1) i r (by omega)

theorem shift (e : ∀i,v (i+d)=v i) (i : Nat) : feed v (i+d)=feed v i := by
  apply unique (f:=fun i => feed v (i+d)) _ (unfoldFeed v)
  intro j
  dsimp only
  rw [unfoldFeed v (j+d),stage,stage,e,show j+d+1=j+1+d by omega]

theorem fixed (v : Plan) (i : Nat) : roll 0 (feed v i)=feed v i := by
  apply unique (f:=fun i => roll 0 (feed v i)) _ (unfoldFeed v)
  intro j
  dsimp only
  rw [unfoldFeed v j]
  unfold stage run4 cell
  rw [rollInstall,rollInstall,rollInstall,rollInstall]

theorem safe (v : Plan) (i r : Nat) : Safe 0 (feed v i) r := by
  induction r generalizing i with
  | zero =>
    refine ⟨fixed v i,?_⟩
    intro x n _ h b t
    have z : Strip x n 715 (Carrier29.word false 0) := by
      rw [Strip,h,unfoldFeed]
      exact fun _ l => if_pos l
    have y := firstPass.still z (t:=t) (fun i _ => b i)
    have a := Route.small (by decide) (firstSafe ⟨t%29,by omega⟩)
    have g := a.period (s:=0+t) (t:=5+t) (by dsimp;omega) (by dsimp;omega)
    exact ⟨(y.take (by decide : 12≤715)).residue g.initial,by omega⟩
  | succ r ih =>
    rw [unfoldFeed]
    have y := safeCell (safeCell (ih (i+1)) (!(v i).2)) (!(v i).1)
    exact (safeCell (safeCell y (v i).2) (v i).1).short (by omega)

theorem path (v : Plan) (i j : Nat) :
    Crossing (feed v i) (feed v (i+j)) (29332*j) (21560*j) := by
  induction j with
  | zero =>
    intro x n _ e f
    simp only [Nat.mul_zero,Ruler.origin]
    exact ⟨e,f⟩
  | succ j ih =>
    have a (b : Bool) (s : RingScan.Tape) : Crossing (cell b s) s 7333 5390 := by
      have h : Crossing (cell b s) s (width (direct b true)) (time (direct b true)) :=
        Crossing.install _ _
      rw [(schedule b true).2.1,(schedule b true).2.2.1] at h
      exact @h
    have z : Crossing (feed v (i+j)) (feed v (i+j+1)) 29332 21560 := by
      rw [unfoldFeed v (i+j)]
      exact Crossing.thenRun (Crossing.thenRun (a _ _) (a _ _))
        (Crossing.thenRun (a _ _) (a _ _))
    rw [Nat.mul_succ,Nat.mul_succ,←Nat.add_assoc i]
    intro x n l e f
    exact Crossing.thenRun ih z l e f

theorem period (h : ∀i,v (i+d)=v i) :
    drop (Wall.supplyAt 0 (feed v 0)) (29332*d*29)=Wall.supplyAt 0 (feed v 0) := by
  have a : Crossing (feed v 0) (feed v (0+d)) (29332*d) (21560*d) := path _ _ _
  rw [shift h] at a
  exact Crossing.spatial a (safe _ _ _)

end Product.Balance.Quad

end Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner
end Rule30.LampStop.Carrier29.Rim
