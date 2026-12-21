import Rule30.LampStopCarrier29RimQuarterDuetBridgeFanAct

/-! Transport an arbitrary count k through the new AND and
recover a pair program on the identical trajectory. No turn number or
bound occurs in the initialization. During each of the k old tests
the gate is low. Only the departure launches the next program. -/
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
set_option exponentiation.threshold 2048

namespace Adjust.Quarter.Duet.Bridge.Rings.Pilot

open Rearm (West Machine)

def pad (s : RingScan.Tape) :=
  Rec.concat (Carrier29.word false 0).testBit 715
    (Rearm.prep (Carrier29.word false 5) 715 (Rearm.carrier 10 976) s)

def setup (b : Bool) (s : RingScan.Tape) := pad (load b s)

variable {x : Row} {n k t p m z : Nat} {b : Bool} {s : RingScan.Tape}

theorem boosted (a : Machine x n k (pad s)) :
    Machine (frame x 976) (n+1430) k s ∧
    Shows (frame x (976+29*k)) (n+1430) (stage 2) := by
  have l := a.space
  have v : Packed x n 0 [false,false] := by
    refine ⟨?_,?_,trivial⟩
    · intro i h
      change West x n i=_
      rw [a.west,pad,Rec.concat,if_pos h]
    intro i h
    rw [Nat.add_assoc]
    change West x n (715+i)=_
    rw [a.west,pad,Rec.concat,if_neg (by omega),Nat.add_sub_cancel_left,
      Rearm.prep,Rec.concat,if_pos h]
  have g : Arrival x (n+1430) 10 (976+29*k) := by
    have h := (a.live.through (u:=[false,false]) (v:=[]) l v).1
    rw [show Carrier29.cost [false,false]=976 by decide,Nat.add_comm (29*k)] at h
    exact h
  have y : West x (n+715)=Rearm.prep (Carrier29.word false 5) 715 (Rearm.carrier 10 976) s := by
    rw [show West x (n+715)=drop (West x n) 715 by funext i;simp [West,drop,Nat.add_assoc],
        a.west,pad,Rec.tail]
  refine ⟨Rearm.common (by omega) g (Rearm.farther (n:=n+715) (m:=715) y),?_⟩
  have f := Rim.amplify (i:=0) (r:=2) l a.live.active (a.live.packed v) (by decide)
  rw [←Ruler.add,Nat.add_comm (29*k)] at f
  exact f

theorem compose (p t z : Nat) (f : ∀i<t,trit x n i=Carrier29.clock (p+i))
    (e : (p+t)%29=z%29) (d : Pair.Signal (frame x t) n z m (some b)) :
    Pair.Signal x n p (t+m) (some b) := by
  have q := d.aligned
  refine ⟨by omega,?_,by rw [Ruler.add];exact d.active⟩
  intro i l
  by_cases h : i<t
  · exact f _ h
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt h)
  rw [Quad.Pulse.Beat.Toggle.trit,Ruler.add]
  exact (d.prior j (by omega)).trans (clock_congr (by omega))

theorem launch (l : 2≤n) (a : Arrival x n 0 (29*k))
    (h : Shows (frame x (29*k)) n (stage 2)) (g : Strip x n 645 (plate b)) :
    Pair.Signal x (n+645) 5 (488+29*k) (some b) := by
  obtain ⟨f,d⟩ := departure l a h g
  have y := d false
  rw [Bool.xor_false,tested,flip,if_neg (by decide),Ruler.add x (29*k) 43] at y
  have r := compose 5 43 48 (by
    intro i w
    have z := f i (by simp [Rearm.carrier];omega)
    simp only [Rearm.carrier,List.getElem_map,List.getElem_range] at z
    exact z) rfl y
  rw [Nat.add_comm 488]
  exact compose 5 (29*k) 5 (g.prior (by decide) (quiet b).1 (quiet b).2 a) (by omega) r

theorem ready (l : 2≤n) (a : Pair.Signal x n p (t+29*k) (some b))
    (g : West x n=Rearm.preload (Rearm.carrier p t) s) :
    Pair.Signal (frame x t) n 0 (29*k) (some b) ∧ West (frame x t) n=s := by
  have e := a.aligned
  have h : Shows x n (Rearm.carrier p t) := by
    intro i d
    simp [Rearm.carrier] at d ⊢
    exact a.prior i (by omega)
  have f := Rearm.release l h g
  simp only [Rearm.carrier,List.length_map,List.length_range] at f
  refine ⟨⟨by omega,?_,by rw [←Ruler.add];exact a.active⟩,f⟩
  intro i d
  rw [Quad.Pulse.Beat.Toggle.trit,←Ruler.add]
  exact (a.prior _ (by omega)).trans (clock_congr (by omega))

theorem charges (a : Machine x n k (setup b s)) :
    (∀j≤k,frame x (1019+29*j) (-↑(n+1492:Nat))=(decide (j=k) && b)) ∧
    (∀e,Pair.Signal (tested (frame x 976) (n+1430) k e) (n+2075) 48 445 (some (b ^^ e))) ∧
    Pair.Signal (frame x 1464) (n+2075) 0 (29*k) (some b) ∧
    West (frame x 1464) (n+2075)=s := by
  obtain ⟨u,h⟩ := boosted (s:=load b s) a
  rw [Ruler.add] at h
  have w := loaded u.west
  have f := departure u.space u.live h w
  have z := ready (by omega) (launch u.space u.live h w) (Rearm.farther u.west)
  rw [←Ruler.add] at z
  refine ⟨?_,f.2,z⟩
  intro j p
  rw [show 1019+29*j=976+(29*j+43) by omega,Ruler.add]
  exact output u.space u.live w p

end Adjust.Quarter.Duet.Bridge.Rings.Pilot
end Rule30.LampStop.Carrier29.Rim
