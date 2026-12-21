import Rule30.LampStopCarrier29RimQuarterDuetBridgeRouteSilent

/-! Comparing the two trigger settings throughout
startup. Each contact gives agreement on a western half-line.
The ordinary light cone fills the gaps between those contacts. -/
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

namespace Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route

open Rearm (West)

variable {x y : Row} {n p r z t s m k : Nat} {a : Bool} {v : Tile.Cells}

theorem coverPads (u : Arrival x n p t) (q : Quiet y n p)
    (g : Packed x n p (List.replicate z false)) (h : Packed y n p (List.replicate z false))
    (w : West x n=West y n) (l : 2≤n) (e : n≤m)
    (i : s≤t+488*z) (d : s+n+472+227*z≤t+m) :
    West (frame x s) m=West (frame y s) m := by
  induction z generalizing n p t with
  | zero => exact (Tile.startTogether w l u.prior q).spread (by omega)
  | succ z ih =>
    by_cases f : m<n+715
    · exact (Tile.startTogether w l u.prior q).spread (by omega)
    rw [List.replicate_succ] at g h
    have c := u.next l g.1
    rw [show charge false=488 by decide] at c
    exact ih c (fun r => h.1.idle (fun j _ => q j)) g.2 h.2
      (Tile.farther w (by omega)) (by omega) (by omega) (by omega) (by omega)

theorem coverLine (u : Pair.Signal x n p t (some a)) (q : Quiet y n p)
    (g : Pair.Stack x n p (path r)) (h : Pair.Stack y n p (path r))
    (a' : Packed x (n+199+481*r) (p+1+4*r) (List.replicate z false))
    (b' : Packed y (n+199+481*r) (p+1+4*r) (List.replicate z false))
    (w : West x n=West y n) (l : 2≤n) (e : n≤m)
    (i : s≤t+344*r+144+488*z) (d : s+n+472+137*r+55+227*z≤t+m) :
    West (frame x s) m=West (frame y s) m := by
  induction r generalizing n p t with
  | zero =>
    by_cases f : m<n+199
    · exact (Tile.startTogether w l u.prior q).spread (by omega)
    exact coverPads (Pair.release u l g.1) (idle (o:=.release) h.1 q) a' b'
      (Tile.farther w (by omega)) (by omega) (by omega) (by omega) (by omega)
  | succ r ih =>
    by_cases f : m<n+481
    · exact (Tile.startTogether w l u.prior q).spread (by omega)
    rw [path,List.replicate_succ,List.cons_append] at g h
    rw [show n+199+481*(r+1)=n+481+199+481*r by omega,
        show p+1+4*(r+1)=p+4+1+4*r by omega] at a' b'
    exact ih (Pair.useBit u l g.1) (idle (o:=.use) h.1 q) g.2 h.2 a' b'
      (Tile.farther w (by omega)) (by omega) (by omega) (by omega) (by omega)

theorem Road.cover (g : Road x 2 r v) (h : Road y 2 r v)
    (u : Pair.Signal x 2840 16 (2043+29*k) (some a)) (q : Quiet y 2840 16)
    (w : West x 2=West y 2) (l : 12≤r) (d : s≤boot r) :
    West (frame x s) (s+width r-boot r+468)=West (frame y s) (s+width r-boot r+468) := by
  unfold boot at d
  exact coverLine u q g.use h.use (z:=compensate r) g.rest h.rest
    (Tile.farther w (by decide)) (by decide) (by unfold width boot;omega)
    (by omega) (by unfold width boot;omega)

end Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route
end Rule30.LampStop.Carrier29.Rim
