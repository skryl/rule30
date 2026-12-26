import Rule30.SuccinctBalanceThirdStock

/-! Initialization is local to each triple. Every raw bit depends on
one record and its position in a fixed period, with no dependence on
an earlier partial sum. -/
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
namespace Product.Balance.Triple
open Rearm (Machine West)
open Rearm (carrier)
variable {v : Plan} {d : Nat}

theorem path (v : Plan) (i j : Nat) :
    Crossing (feed v i) (feed v (i+j)) (44713*j) (32828*j) := by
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
    have w (a₁ a₂ a₃ : Bool) (s : RingScan.Tape) :
        Crossing (cell a₁ (cell a₂ (cell a₃ s))) s 21999 16170 :=
      Crossing.thenRun (a _ _) (Crossing.thenRun (a _ _) (a _ _))
    have z : Crossing (feed v (i+j)) (feed v (i+j+1)) 44713 32828 := by
      rw [unfoldFeed v (i+j)]
      exact Crossing.thenRun (w _ _ _ _) (Crossing.thenRun (crossPad _) (w _ _ _ _))
    rw [Nat.mul_succ,Nat.mul_succ,←Nat.add_assoc i]
    intro x n l e f
    exact Crossing.thenRun ih z l e f

theorem period (h : ∀i,v (i+d)=v i) :
    drop (Wall.supplyAt 0 (feed v 0)) (44713*d*29)=Wall.supplyAt 0 (feed v 0) := by
  have a : Crossing (feed v 0) (feed v (0+d)) (44713*d) (32828*d) := path _ _ _
  rw [shift h] at a
  exact Crossing.spatial a (safe _ _ _)

theorem cut (v : Plan) (i : Nat) :
    ∃x,Quiet x (2+44713*i) 0 ∧ West x (2+44713*i)=feed v i ∧
      West (frame x (28*(6+32828*i))) (2+44713*i)=
        drop (Wall.supplyAt 0 (feed v 0)) (44713*i) := by
  obtain ⟨x,h,b⟩ := mock (Wall.supplyAt 0 (feed v 0)) 23
  have z := Rearm.release (s:=feed v 0) (n:=2) (by decide)
    (Before.seen (p:=23) (t:=6) (fun i _ => b i)) h
  rw [show (carrier 23 6).length=6 by simp [carrier]] at z
  have g := path v 0 i (by decide) z (later b (by decide))
  rw [Nat.zero_add] at g
  have a := (safe v 0 0).pre (p:=23) (k:=6) (by decide)
  have d := idlePeriod (n:=2) (by decide) b (by rw [h];exact a.fixed) 0 (6+32828*i)
  rw [Nat.zero_add,Ruler.origin,h] at d
  refine ⟨_,g.2,g.1,?_⟩
  rw [←Ruler.add,←Ruler.add,show 6+(32828*i+28*(6+32828*i))=29*(6+32828*i) by omega,
    dropWest,d]

theorem chosen {v u : Plan} {i : Nat} (e : v i=u i) :
    Agree (drop (Wall.supplyAt 0 (feed v 0)) (44713*i))
      (drop (Wall.supplyAt 0 (feed u 0)) (44713*i)) 44713 := by
  obtain ⟨x,a,h,f⟩ := cut v i
  obtain ⟨y,b,g,r⟩ := cut u i
  rw [←f,←r]
  apply preserve (by omega) a b
  rw [h,g,unfoldFeed v i,unfoldFeed u i]
  rw [e]
  exact local6 (m:=0) (by intro _ l;omega) _

theorem isolated (v : Plan) (j : Nat) :
    Wall.supplyAt 0 (feed v 0) j=Wall.supplyAt 0 (feed (fun _ => v (j/44713)) 0) j := by
  have y := chosen (v:=v) (u:=fun _ => v (j/44713)) (i:=j/44713) rfl (j%44713) (by omega)
  rw [drop,drop,show 44713*(j/44713)+j%44713=j by omega] at y
  exact y

theorem rawBit (v : Plan) (j : Nat) :
    Wall.supplyAt 0 (feed v 0) j=
      Wall.supplyAt 0 (feed (fun _ => v (j/44713)) 0) (j%1296677) :=
  (isolated v j).trans (reduce (period (d:=1) (v:=fun _ => v (j/44713)) (fun _ => rfl)) j)

end Product.Balance.Triple

end Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner
end Rule30.LampStop.Carrier29.Rim
