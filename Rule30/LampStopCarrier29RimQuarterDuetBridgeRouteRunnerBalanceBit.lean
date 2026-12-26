import Rule30.LampStopCarrier29RimQuarterDuetBridgeRouteRunnerBalancePeriod

/-! Recover any raw bit using just one chosen
program symbol and a fixed bounded index into a constant board.
No information about earlier choices enters this formula. -/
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
set_option maxRecDepth 2700
set_option maxHeartbeats 2100000
set_option exponentiation.threshold 8192

namespace Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner
namespace Product.Balance
open Rearm (West carrier)
variable {x y : Row} {n m t : Nat}

theorem preserve (l : 2≤n) (a : Quiet x n 0) (b : Quiet y n 0)
    (e : Agree (West x n) (West y n) m) (t : Nat) :
    Agree (West (frame x t) n) (West (frame y t) n) m := by
  let z := complete x n (West y n)
  have f : Quiet z n 0 := by
    have h : ∀i≥(1:Int)-↑n,z i=x i := fun _ _ => if_neg (by omega)
    intro i
    rw [←a i,Quad.Pulse.Beat.Toggle.trit,Quad.Pulse.Beat.Toggle.trit,
      Ruler.same h _ _ (by omega),Ruler.same h _ _ (by omega)]
  have c := Tile.sameAfter (completed x n (West y n)) l (t:=t)
    (p:=0) (fun i _ => f i) (fun i _ => b i)
  rw [←c]
  intro j u
  change frame x t (-↑(n+j:Nat))=frame _ t _
  exact Ruler.same (localCopy e) _ _ (by omega)

theorem cut (v : Bits) (i : Nat) :
    ∃x,Quiet x (2+14666*i) 0 ∧ West x (2+14666*i)=feed v i ∧
      West (frame x (28*(6+10780*i))) (2+14666*i)=
        drop (Wall.supplyAt 0 (feed v 0)) (14666*i) := by
  obtain ⟨x,h,b⟩ := mock (Wall.supplyAt 0 (feed v 0)) 23
  have z := Rearm.release (s:=feed v 0) (n:=2) (by decide)
    (Before.seen (p:=23) (t:=6) (fun i _ => b i)) h
  rw [show (carrier 23 6).length=6 by simp [carrier]] at z
  have g := passage v 0 i (by decide) z (later b (by decide))
  rw [Nat.zero_add] at g
  have a := (safe v 0 0).pre (p:=23) (k:=6) (by decide)
  have d := idlePeriod (n:=2) (by decide) b (by rw [h];exact a.fixed) 0 (6+10780*i)
  rw [Nat.zero_add,Ruler.origin,h] at d
  refine ⟨_,g.2,g.1,?_⟩
  rw [←Ruler.add,←Ruler.add,show 6+(10780*i+28*(6+10780*i))=29*(6+10780*i) by omega,
    dropWest,d]

theorem chosen {v u : Bits} {i : Nat} (e : v i=u i) :
    Agree (drop (Wall.supplyAt 0 (feed v 0)) (14666*i))
      (drop (Wall.supplyAt 0 (feed u 0)) (14666*i)) 14666 := by
  obtain ⟨x,a,h,f⟩ := cut v i
  obtain ⟨y,b,g,r⟩ := cut u i
  rw [←f,←r]
  apply preserve (by omega) a b
  rw [h,g,unfoldFeed v i,unfoldFeed u i,e]
  exact pairLocal (m:=0) (by intro _ l;omega) _

theorem isolated (v : Bits) (j : Nat) :
    Wall.supplyAt 0 (feed v 0) j=Wall.supplyAt 0 (feed (fun _ => v (j/14666)) 0) j := by
  have y := chosen (v:=v) (u:=fun _ => v (j/14666)) (i:=j/14666) rfl (j%14666) (by omega)
  rw [drop,drop,show 14666*(j/14666)+j%14666=j by omega] at y
  exact y

theorem reduce {s : RingScan.Tape} {d : Nat} (h : drop s d=s) (j : Nat) :
    s j=s (j%d) := by
  have e (u m : Nat) : s (d*u+m)=s m := by
    induction u with
    | zero => simp
    | succ u ih =>
      rw [Nat.mul_succ,show d*u+d+m=d+(d*u+m) by omega]
      exact (congrFun h _).trans ih
  exact (congrArg s (Nat.div_add_mod j d).symm).trans (e _ _)

theorem rawBit (v : Bits) (j : Nat) :
    Wall.supplyAt 0 (feed v 0) j=
      Wall.supplyAt 0 (feed (fun _ => v (j/14666)) 0) (j%850628) :=
  (isolated v j).trans (reduce (period (d:=2) (v:=fun _ => v (j/14666)) (fun _ => rfl)) j)

theorem rawShort (v : Bits) (j : Nat) :
    Wall.supplyAt 0 (feed v 0) j=
      Wall.supplyAt 0 (feed (fun _ => v (j/14666)) 0) (j%425314) :=
  (isolated v j).trans (reduce (period (d:=1) (v:=fun _ => v (j/14666)) (fun _ => rfl)) j)

end Product.Balance

end Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner
end Rule30.LampStop.Carrier29.Rim
