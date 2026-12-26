import Rule30.LampStopCarrier29RimQuarterDuetBridgeRouteRunnerFront

/-! Exact first hit at a fixed twelve-site detector.
The proof covers every tick, including startup, every positive
iteration, and the interval before the last zero read. -/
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
set_option maxRecDepth 3100
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 8192

namespace Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner
namespace Product
open Rearm (Machine West)
variable {x : Row} {n k t : Nat} {p q : Bool}

theorem covered (h : Machine x n k (stock p q)) (u v : List Op)
    (f : direct p q=u++v) (g : 1464+ticks u≤t)
    (l : 2075+rays u+2*(t-(1464+ticks u)-29*k)≤473+t) :
    ¬Tile.Mark.present (frame x t) (n+(473+t)) := by
  have a : Machine x n k (install (u++v) (stock p q)) := by
    rw [←f]
    conv => arg 4;rhs;unfold stock
    rw [←returnInstall]
    exact h
  have y := partialRun a
  have z := shield (shieldRest (direct p q) v 67) y.space y.west y.pulse.prior
    (t-(1464+ticks u)) (n+(473+t)) (by omega)
  rw [←Ruler.add,Nat.add_sub_of_le g] at z
  exact z

theorem positive (h : Machine x n k (stock p q)) (e : 66≤k) (g : t<7333) :
    ¬Tile.Mark.present (frame x t) (n+(473+t)) := by
  by_cases a : t≤4301
  · exact shield (idleStock (direct p q) 67) h.space h.west h.live.prior _ _ (by omega)
  by_cases b : t≤5154
  · exact covered h [] (direct p q) rfl (by rw [ticks];omega) (by rw [ticks,rays];omega)
  by_cases c : t≤6686
  · exact covered h (lead p q) [.write true,.write true,.charge] rfl
      (by simp [lead,ticks,Op.base];omega) (by simp [lead,ticks,rays,Op.base,Op.span];omega)
  exact covered h (direct p q) [] (List.append_nil _).symm
    (by simp [direct,next,lead,ticks,Op.base];omega)
    (by simp [direct,next,lead,ticks,rays,Op.base,Op.span];omega)

theorem early (h : Machine x n (rate p q*k) (stock p q)) (l : t<7333*k+1019) :
    ¬Tile.Mark.present (frame x t) (n+(473+t)) := by
  by_cases y : t<7333*k
  · have a := returns h (j:=t/7333) (by omega)
    have r : 66≤rate p q*(k-t/7333) := by
      have u : 66≤rate p q := by cases p <;> cases q <;> decide
      have f := Nat.mul_le_mul_left (rate p q) (by omega : 1≤k-t/7333)
      rw [Nat.mul_one] at f
      omega
    have z := positive a r (t:=t%7333) (by omega)
    rw [←Ruler.add,show 7333*(t/7333)+t%7333=t by omega,
      show n+7333*(t/7333)+(473+t%7333)=n+(473+t) by omega] at z
    exact z
  have a := returns h (Nat.le_refl _)
  rw [Nat.sub_self,Nat.mul_zero] at a
  have z := low a (t:=t-7333*k) (by omega)
  rw [←Ruler.add,show 7333*k+(t-7333*k)=t by omega,
      show n+7333*k+(473+(t-7333*k))=n+(473+t) by omega] at z
  exact z

theorem startup (p q : Bool) (w : List Bool) (l : t<6) :
    ¬Tile.fires (run (board p q w) t) := by
  have u := (Carrier29.visit (pins w) []).1
  rw [List.append_nil,Carrier29.port,Carrier29.date] at u
  have g := Wall.initial u
  have h : Before (board p q w) 2 23 6 := by
    have e : ∀i≥(-1:Int),board p q w i=
        Sensor.translate (Carrier29.board true (pins w)) (-↑(715*(pins w).length:Nat)) i := by
      intro i y
      rw [board,Wall.startFrom,if_neg (by omega),Sensor.translate,Int.sub_eq_add_neg]
    intro i a
    have z := pinLength w
    rw [Quad.Pulse.Beat.Toggle.trit,Ruler.same e _ _ (by omega),Ruler.same e _ _ (by omega)]
    exact (g.prior i (by omega)).trans (clock_congr (by unfold Carrier29.offset;omega))
  have a : West (board p q w) 2=Wall.supplyAt 0 (stock p q) := by
    funext i
    change board p q w (-↑(2+i:Nat))=_
    rw [board,Wall.startFrom,if_pos (by omega),show (-(-↑(2+i:Nat))-2:Int).toNat=i by omega]
  rw [Tile.located]
  exact shield (fun r => (idleStock (direct p q) 67 r).pre (p:=23) (k:=6) (by decide))
    (by decide) a h t _ (by omega)

theorem onset (p q : Bool) (w : List Bool) :
    Tile.first (board p q w) (stamp (stepsToZero p q w)) := by
  constructor
  · rw [Tile.located]
    have y := high (depleted p q w)
    rw [←Ruler.add,
        show 6+7333*stepsToZero p q w+(1019+29*0)=stamp (stepsToZero p q w) by unfold stamp;omega,
        show 2+7333*stepsToZero p q w+1492=stamp (stepsToZero p q w)+469 by unfold stamp;omega] at y
    exact y
  intro i l
  by_cases h : i<6
  · exact startup _ _ _ h
  rw [Tile.located]
  have z := early (init p q w) (t:=i-6) (by unfold stamp at l;omega)
  rw [←Ruler.add,show 6+(i-6)=i by omega,show 2+(473+(i-6))=i+469 by omega] at z
  exact z

end Product

end Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner
end Rule30.LampStop.Carrier29.Rim
