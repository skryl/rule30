import Rule30.LampStopCarrier29RimQuarterDuetBridgeRouteRunnerQuad

/-! The whole input count persists across quartets.
All positive intervals are protected, even between query ticks. -/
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
set_option maxRecDepth 3500
set_option maxHeartbeats 2700000
set_option exponentiation.threshold 8192

namespace Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner
namespace Product.Balance.Quad
open Rearm (Machine West)
variable {v : Plan} {n k i j r : Nat} {x : Row} {s : RingScan.Tape}

theorem cellFixed (h : roll 0 s=s) (b : Bool) : roll 0 (cell b s)=cell b s := by
  rw [cell,rollInstall,h]

theorem debit (h : Machine x n (266*(k+1)) (feed v i)) :
    Machine (frame x 29332) (n+29332) (266*k) (feed v (i+1)) := by
  rw [unfoldFeed] at h
  have f := fixed v (i+1)
  have g := cellFixed f (!(v i).2)
  have a := cellFixed g (!(v i).1)
  have b := debitCell h (cellFixed a (v i).2) (by omega)
  have c := debitCell b a (by omega)
  have d := debitCell c g (by omega)
  have u := debitCell d f (by cases (v i).1 <;> cases (v i).2 <;> simp <;> omega)
  rw [←Ruler.add,←Ruler.add,←Ruler.add,Nat.add_assoc n,Nat.add_assoc n,Nat.add_assoc n,
    show 266*(k+1)+(v i).1.toNat-67+(v i).2.toNat-67+(!(v i).1).toNat-67+
      (!(v i).2).toNat-67=266*k by cases (v i).1 <;> cases (v i).2 <;> simp <;> omega] at u
  exact u

theorem budget (h : Machine x n (266*k) (feed v i)) (l : j≤k) :
    Machine (frame x (29332*j)) (n+29332*j) (266*(k-j)) (feed v (i+j)) := by
  induction j with
  | zero => simp [Ruler.origin];exact h
  | succ j ih =>
    have z := ih (by omega)
    rw [show k-j=k-(j+1)+1 by omega] at z
    have u := debit z
    rw [←Ruler.add,Nat.add_assoc n,Nat.add_assoc i] at u
    rw [Nat.mul_succ]
    exact u

theorem positive (h : Machine x n (266*(k+1)) (feed v i)) (l : r<29332) :
    ¬Tile.Mark.present (frame x r) (n+(473+r)) := by
  rw [unfoldFeed] at h
  have f := fixed v (i+1)
  have g := cellFixed f (!(v i).2)
  have a := cellFixed g (!(v i).1)
  by_cases p : r<7333
  · exact earlier h (by omega) p
  have b := debitCell h (cellFixed a (v i).2) (by omega)
  by_cases q : r<14666
  · have y := earlier b (by omega) (r:=r-7333) (by omega)
    rw [←Ruler.add,show 7333+(r-7333)=r by omega,
      show n+7333+(473+(r-7333))=n+(473+r) by omega] at y
    exact y
  have c := debitCell b a (by omega)
  by_cases t : r<21999
  · have y := earlier c (by omega) (r:=r-14666) (by omega)
    rw [←Ruler.add,←Ruler.add,show 7333+(7333+(r-14666))=r by omega,
      show n+7333+7333+(473+(r-14666))=n+(473+r) by omega] at y
    exact y
  have d := debitCell c g (by omega)
  rw [unfoldFeed v (i+1),stage,run4] at d
  have y := earlier d (by cases (v i).1 <;> simp <;> omega) (r:=r-21999) (by omega)
  rw [←Ruler.add,←Ruler.add,←Ruler.add,
    show 7333+(7333+(7333+(r-21999)))=r by omega,
    show n+7333+7333+7333+(473+(r-21999))=n+(473+r) by omega] at y
  exact y

theorem early (h : Machine x n (266*k) (feed v i)) (l : r<29332*k+1019) :
    ¬Tile.Mark.present (frame x r) (n+(473+r)) := by
  induction k generalizing x n i r with
  | zero =>
    rw [unfoldFeed] at h
    exact Balance.quiet h l
  | succ k ih =>
    by_cases z : r<29332
    · exact positive h z
    have y := ih (debit h) (r:=r-29332) (by omega)
    rw [←Ruler.add,show 29332+(r-29332)=r by omega,
        show n+29332+(473+(r-29332))=n+(473+r) by omega] at y
    exact y

theorem update (h : Machine x n k (feed v i)) :
    Machine (frame x 21560) (n+29332) (k+2) (feed v (i+1)) := by
  rw [unfoldFeed] at h
  have a := cellStep (cellStep (cellStep (cellStep h)))
  rw [←Ruler.add,←Ruler.add,←Ruler.add,Nat.add_assoc n,Nat.add_assoc n,Nat.add_assoc n,
      show k+(v i).1.toNat+(v i).2.toNat+(!(v i).1).toNat+(!(v i).2).toNat=k+2 by
        cases (v i).1 <;> cases (v i).2 <;> simp <;> omega] at a
  exact a

theorem forward (h : Machine x n k (feed v i)) (j : Nat) :
    Machine (frame x (21560*j)) (n+29332*j) (k+2*j) (feed v (i+j)) := by
  induction j with
  | zero => simp [Ruler.origin];exact h
  | succ j ih =>
    have y := update ih
    rw [←Ruler.add,Nat.add_assoc n,Nat.add_assoc k,Nat.add_assoc i] at y
    rw [Nat.mul_succ,Nat.mul_succ,Nat.mul_succ]
    exact y

end Product.Balance.Quad

end Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner
end Rule30.LampStop.Carrier29.Rim
