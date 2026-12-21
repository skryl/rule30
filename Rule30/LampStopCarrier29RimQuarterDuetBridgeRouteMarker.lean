import Rule30.LampStopCarrier29RimQuarterDuetBridgeRouteEdit

/-! A common continuation for either flag.
Once the actual marker is present there is no remaining old
date in the western preparation. Every unused table cell returns
to its initial phase. -/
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

def delay (r : Nat) := 138+344*r+488*compensate r

variable {x y : Row} {v : Tile.Cells} {n p t k r : Nat} {b : Bool}

theorem copyUses {s : List Pair.Op} (h : Pair.Stack x n p s) (g : West x n=West y n) :
    Pair.Stack y n p s := by
  induction s generalizing n p with
  | nil => trivial
  | cons d s ih =>
    refine ⟨?_,ih h.2 (Tile.farther g (by omega))⟩
    intro i l
    exact (congrFun g i).symm.trans (h.1 i l)

theorem copyPads {s : List Bool} (h : Packed x n p s) (g : West x n=West y n) :
    Packed y n p s := by
  induction s generalizing n p with
  | nil => trivial
  | cons d s ih =>
    refine ⟨?_,ih h.2 (Tile.farther g (by omega))⟩
    intro i l
    exact (congrFun g i).symm.trans (h.1 i l)

theorem copyStock (h : Tile.Fresh x n v) (g : West x n=West y n) : Tile.Fresh y n v := by
  intro j
  rw [Strip,←Tile.farther g (m:=n+3741*j) (by omega)]
  exact h j

theorem phaseStock (h : Tile.Fresh x n v) (q : Before x n 23 t) (z : t%29=0) :
    Tile.Fresh (frame x t) n v := by
  have u (i : Nat) : Before x (n+3741*i) 23 t := by
    induction i with
    | zero => simpa
    | succ i ih =>
      rw [Nat.mul_succ,←Nat.add_assoc]
      exact (Tile.initial _).carries (h i) ih
  intro j
  apply (Tile.initial _).ready (h j) (u j)
  rw [z]
  cases v j <;> decide +kernel

theorem Road.drive (g : Road y n r v) (q : Quiet y (n+2838) 16)
    (f : Pair.Signal x (n+2838) 0 0 (some b))
    (h : West x (n+2838)=West (frame y (2043+29*k)) (n+2838)) :
    let z := frame x (delay r)
    Arrival z (n+width r) 23 (6+29*(r*b.toNat)) ∧ Tile.Fresh z (n+width r) v := by
  have u := Route.rest g.use q
  have w := u.through (u:=space r) (v:=[]) (by rw [List.append_nil];exact g.rest)
  rw [space,List.length_replicate,show n+2838+199+481*r+715*compensate r=n+width r by
    unfold width;omega] at w
  have d := (restore r).1
  have e := (restore r).2.1
  have a : Quiet y (n+width r) 23 := fun i => (w i).trans (clock_congr (by omega))
  have c : Pair.Stack x (n+2838) 0 (path r) :=
    copyUses (Pair.period (Pair.quiet g.use (fun i _ => q i)) (by omega)) h.symm
  have z : Packed x (n+3037+481*r) (1+4*r) (space r) :=
    copyPads (period (Carrier29.quiet g.rest (t:=2043+29*k) (fun i _ => u i))
      (by omega)) (Tile.farther h.symm (by omega))
  obtain ⟨m,s,_⟩ := Pair.loop r f (by omega) (v:=[.release]) c
  have j := Pair.release m (by omega) s
  rw [show n+2838+481*r+199=n+3037+481*r by omega,show 0+4*r+1=1+4*r by omega] at j
  have o := (j.through (u:=space r) (v:=[]) (by omega) (by rw [List.append_nil];exact z)).1
  simp only [space,List.length_replicate,Carrier29.cost,List.count_replicate,
    Bool.false_eq_true,show (false==true)=false by decide,if_false,Nat.mul_zero,Nat.add_zero] at o
  rw [show n+3037+481*r+715*compensate r=n+width r by unfold width;omega,
    show 0+344*r+29*(r*b.toNat)+144+488*compensate r=delay r+(6+29*(r*b.toNat))
      by unfold delay;omega] at o
  have ih : Before x (n+width r) (1+4*r+5*compensate r) (delay r) :=
    fun i l => o.prior _ (by omega)
  have ih' : Quiet (frame y (2043+29*k)) (n+width r) (1+4*r+5*compensate r) :=
    later a (by omega)
  have eq := Tile.sameAfter (Tile.farther h (m:=n+width r) (by unfold width;omega))
    (by unfold width;omega) ih (fun i _ => ih' i)
  rw [←Ruler.add] at eq
  have u' : 2043+29*k+delay r=boot r+29*k := by unfold delay boot;omega
  refine ⟨⟨by omega,?_,by rw [←Ruler.add];exact o.active⟩,
    copyStock (phaseStock g.stock (fun i _ => a i) (by omega)) eq.symm⟩
  intro i l
  rw [Quad.Pulse.Beat.Toggle.trit,←Ruler.add]
  exact (o.prior _ (by omega)).trans (clock_congr (by omega))

end Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route
end Rule30.LampStop.Carrier29.Rim
