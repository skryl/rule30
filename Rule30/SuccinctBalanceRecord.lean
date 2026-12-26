import Rule30.SuccinctBalanceQuiet

/-! Before either input has reached the next pilot plate, its
complete western field agrees with the quiet trajectory. The
alignment at that plate is independent of both inputs. -/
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
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 8192

namespace Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner
namespace Product.Balance.Quad
open Rearm (Machine West)
attribute [local irreducible] Rule30.run
set_option maxHeartbeats 4900000
variable {x y : Row} {s z : RingScan.Tape} {v : Plan} {n i j t k d u r : Nat} {b : Bool}

theorem Rest.pulse (a : Rest y n (cell b s)) (l : 2≤n) (g : roll 0 s=s) :
    Rest (frame y (age b)) (n+7333) s := by
  rw [age,Ruler.add]
  exact (a.next l (singleCross b s)).shift (by omega) g b.toNat

theorem padsAgree (h : Machine x n 0 (Pilot.pad s))
    (a : Rest y n (Pilot.pad s)) : Tile.Trail x y (n+1430) 976 := by
  have p : Packed x n 0 [false,false] := by
    refine ⟨?_,?_,trivial⟩
    · intro i e
      change West x n i=_
      rw [h.west,Pilot.pad,Rec.concat,if_pos e]
    intro i e
    rw [Nat.add_assoc]
    change West x n (715+i)=_
    rw [h.west,Pilot.pad,Rec.concat,if_neg (by omega),Nat.add_sub_cancel_left,
      Rearm.prep,Rec.concat,if_pos e]
  have v : Packed y n 0 [false,false] := by
    have w := h.west.trans a.1.symm
    refine ⟨?_,?_,trivial⟩
    · intro i e
      change West y n i=_
      rw [←w]
      exact p.1 i e
    intro i e
    change West y (n+715) i=_
    rw [←Tile.farther w (by omega : n≤n+715)]
    exact p.2.1 i e
  have q : Quiet y (n+1430) 10 :=
    a.2.through (u:=[false,false]) (v:=[]) v
  have g : Arrival x (n+1430) 10 976 :=
    (h.live.through (u:=[false,false]) (v:=[]) h.space p).1
  exact Tile.startTogether (Tile.farther (h.west.trans a.1.symm) (by omega))
    (by omega) g.prior q

theorem settle (h : Machine x n 0 (feed v i)) (a : Rest y n (feed v i)) :
    Tile.Trail x y (n+16096) 11756 := by
  rw [unfoldFeed] at h a
  let b := (v i).1
  let c := (v i).2
  have f := SafeAll (safe v (i+1)) (!c)
  have g := SafeAll f (!b)
  have u := SafeAll g c
  have p := shot h u
  have r := a.pulse h.space (u 0).fixed
  have p' := shot p g
  have r' := r.pulse p.space (g 0).fixed
  let z := Pilot.load true (Feedback.load (direct (!b) true)
    (Feedback.close (cell (!c) (feed v (i+1)))))
  have e := padsAgree (s:=z) p' r'
  have v₀ : Tile.Trail x y (n+16096) (age b) := by
    intro j d
    have l : age b≤5419 := by cases b <;> decide
    exact together h a (by omega)
  have v₁ : Tile.Trail (frame x (age b)) (frame y (age b)) (n+16096) (age c) := by
    rw [show n+16096=n+7333+8763 by omega]
    exact mid p r
  rw [show n+7333+7333+1430=n+16096 by omega] at e
  have w := hold v₀ (hold v₁ e)
  intro j f
  exact w j (by unfold age;omega)

theorem Rest.align (a : Rest y n (feed v i)) (l : 2≤n) :
    Quiet (frame y 11756) (n+16096) 0 := by
  rw [unfoldFeed] at a
  have p := a.next l (singleCross (v i).1 _)
  have q := p.next (by omega) (singleCross (v i).2 _)
  have g := q.next (by omega) (Crossing.pad _)
  rw [←Ruler.add,←Ruler.add,show n+7333+7333+1430=n+16096 by omega] at g
  exact g.2

end Product.Balance.Quad

end Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner
end Rule30.LampStop.Carrier29.Rim
