import Rule30.LampStopCarrier29RimQuarterDuetBridgeRouteRunnerQuadGate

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
namespace Product.Balance.Quad
open Rearm (West carrier)
variable {x y : Row} {n m t : Nat}

theorem cut (v : Plan) (i : Nat) :
    ∃x,Quiet x (2+29332*i) 0 ∧ West x (2+29332*i)=feed v i ∧
      West (frame x (28*(6+21560*i))) (2+29332*i)=
        drop (Wall.supplyAt 0 (feed v 0)) (29332*i) := by
  obtain ⟨x,h,b⟩ := mock (Wall.supplyAt 0 (feed v 0)) 23
  have z := Rearm.release (s:=feed v 0) (n:=2) (by decide)
    (Before.seen (p:=23) (t:=6) (fun i _ => b i)) h
  rw [show (carrier 23 6).length=6 by simp [carrier]] at z
  have g := path v 0 i (by decide) z (later b (by decide))
  rw [Nat.zero_add] at g
  have a := (safe v 0 0).pre (p:=23) (k:=6) (by decide)
  have d := idlePeriod (n:=2) (by decide) b (by rw [h];exact a.fixed) 0 (6+21560*i)
  rw [Nat.zero_add,Ruler.origin,h] at d
  refine ⟨_,g.2,g.1,?_⟩
  rw [←Ruler.add,←Ruler.add,show 6+(21560*i+28*(6+21560*i))=29*(6+21560*i) by omega,
    dropWest,d]

theorem chosen {v u : Plan} {i : Nat} (e : v i=u i) :
    Agree (drop (Wall.supplyAt 0 (feed v 0)) (29332*i))
      (drop (Wall.supplyAt 0 (feed u 0)) (29332*i)) 29332 := by
  obtain ⟨x,a,h,f⟩ := cut v i
  obtain ⟨y,b,g,r⟩ := cut u i
  rw [←f,←r]
  apply preserve (by omega) a b
  rw [h,g,unfoldFeed v i,unfoldFeed u i]
  have y := local4 (m:=0) (s:=feed v (i+1)) (t:=feed u (i+1)) (by intro _ l;omega) v i
  unfold stage at y ⊢
  conv at y => arg 2;rw [e]
  exact y

theorem isolated (v : Plan) (j : Nat) :
    Wall.supplyAt 0 (feed v 0) j=Wall.supplyAt 0 (feed (fun _ => v (j/29332)) 0) j := by
  have y := chosen (v:=v) (u:=fun _ => v (j/29332)) (i:=j/29332) rfl (j%29332) (by omega)
  rw [drop,drop,show 29332*(j/29332)+j%29332=j by omega] at y
  exact y

theorem rawBit (v : Plan) (j : Nat) :
    Wall.supplyAt 0 (feed v 0) j=
      Wall.supplyAt 0 (feed (fun _ => v (j/29332)) 0) (j%850628) :=
  (isolated v j).trans (reduce (period (d:=1) (v:=fun _ => v (j/29332)) (fun _ => rfl)) j)

theorem west {v : Plan} (h : ∀i,v (i+d)=v i) (w : List Bool) (b : Bool)
    (i : Int) (e : i≤ -2) :
    row v w b i=row v [] false i ∧ row v w b (i-↑(29332*d*29:Nat))=row v w b i := by
  rw [row,row,row,if_pos e,if_pos e,if_pos (by omega)]
  have a := congrFun (period h) (-i-2).toNat
  rw [drop] at a
  rw [show (-(i-↑(29332*d*29:Nat))-2).toNat=29332*d*29+(-i-2).toNat by omega]
  exact ⟨rfl,a⟩

theorem east (v : Plan) (w : List Bool) (b : Bool) (i : Int)
    (l : 19+↑(715*(pins w).length:Nat)≤i) : row v w b i=Wall.eastern 0 i := by
  rw [row,if_neg (by omega)]
  have y := Tile.Board.right Tile.Board.ordinary b (length w) i l
  rw [Tile.Board.seed,if_neg (by omega)] at y
  exact y


def operand (b : Bool) : Plan := fun i => (parity i,b)

theorem fixedBackgrounds (w : List Bool) (b pin : Bool) :
    (∀i≤(-2:Int),row (operand pin) w b i=row (operand pin) [] false i ∧
      row (operand pin) w b (i-1701256)=row (operand pin) w b i) ∧
    ∀i : Int,19+↑(715*(pins w).length:Nat)≤i → row (operand pin) w b i=Wall.eastern 0 i := by
  have a : ∀i,operand pin (i+2)=operand pin i := by
    intro i
    unfold operand parity
    rw [show (i+2)%2=i%2 by omega]
  exact ⟨west a w b,east _ _ _⟩

theorem pinGate {w : List Bool} {b pin : Bool} {t : Nat}
    (f : Tile.first (row (operand pin) w b) t) :
    (signal (run (row (operand pin) w b) (t+10780)) ↔ w.count true%2=0 ∧ pin=false) := by
  rw [(output f).2.2.2.2.1]
  cases pin <;> simp [nor,operand,parity,count] <;> omega

end Product.Balance.Quad

end Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner
end Rule30.LampStop.Carrier29.Rim
