import Rule30.LampStopCarrier29RimQuarterDuetBridgeRouteRunnerCheckerFourCommand

/-! Simultaneous four-bit sum of a population
and a generated control. -/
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
set_option maxRecDepth 3400
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 8192

namespace Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner
namespace Product.Checker
open Rearm (West Machine)
namespace Dial.FourBit

def pins (w : List Bool) := Rim.copies 88 w ++ List.replicate ((7-88*w.length%7)%7) false
def origin (w : List Bool) := Wall.boot (pins w).length
def whole (w : List Bool) (p q : Bool) :=
  Wall.startFrom (pins w).length (supply p q) (pins w)
def board (w : List Bool) (p q : Bool) : Row :=
  fun j => if j< -18986 then false else whole w p q j
def gate (w : List Bool) := origin w+(4329+29*(88*w.count true))
def decision (w : List Bool) (x : Row) := run x (gate w) (↑(gate w)-5891)
def tick (w : List Bool) (a : Bool) := origin w+stamp (w.count true) a

theorem finite (w : List Bool) (p q : Bool) :
    (∀j<(-18986:Int),board w p q j=false) ∧
    (∀j : Int,19+↑(715*(pins w).length:Nat)≤j → board w p q j=Wall.eastern 0 j) := by
  refine ⟨fun _ e => if_pos e,?_⟩
  intro j l
  have e : (pins w).length%7=0 := by simp [pins,Rim.width];omega
  rw [board,if_neg (by omega),whole,
    Wall.rightFrom (j:=0) _ _ (by omega) j (by omega),Wall.eastern,Wall.eastern]
  rw [show (j-↑(715*(pins w).length:Nat)+1)%35=(j-↑(715*0:Nat)+1)%35 by omega]

theorem uniform {v w : List Bool} (e : w.length=v.length) (p q : Bool) (j : Int) (l : j≤ -2) :
    board w p q j=board v p q j := by
  have h : (pins w).length=(pins v).length := by simp [pins,Rim.width,e]
  rw [board,board,whole,whole,Wall.startFrom,Wall.startFrom,if_pos l,if_pos l,h]

theorem start (w : List Bool) (p q : Bool) :
    Machine (frame (whole w p q) (origin w)) 2 (88*w.count true) (supply p q) := by
  have h := Wall.launchFrom (L:=(pins w).length) (j:=0) (supply p q) (pins w) (by omega)
  rw [Nat.mul_zero,Nat.zero_add,show (pins w).count true=88*w.count true by simp [pins,Rim.tally,List.count_append,List.count_replicate]] at h
  exact h

theorem execute (w : List Bool) (p q : Bool) :
    let x := board w p q
    let a := decision w x
    a=(p&&q) ∧ Strip (frame x (tick w a)) 18974 13 (result (w.count true) a) := by
  have e : ∀j≥(-18986:Int),board w p q j=whole w p q j :=
    fun j h => if_neg (by omega)
  have b := (gated (start w p q)).1
  have f := transmitted (start w p q)
  have y : decision w (board w p q)=(p&&q) := by
    rw [both,←Ruler.add,Ruler.frame] at b
    rw [decision,gate,←show 1-↑(2+5890:Nat)+↑(origin w+(4329+29*(88*w.count true)):Nat)=
      (↑(origin w+(4329+29*(88*w.count true)):Nat)-5891:Int) by omega,←Ruler.frame,
      Ruler.same e _ _ (by omega)]
    exact b
  dsimp only
  rw [y]
  refine ⟨rfl,?_⟩
  rw [←Ruler.add] at f
  intro i h
  change frame (board w p q) _ (-↑(18974+i:Nat))=_
  rw [Ruler.same e _ _ (by omega)]
  exact f i h

theorem outputs (w : List Bool) (p q : Bool) :
    let x := board w p q
    let a := decision w x
    let t := tick w a
    let m := w.count true+a.toNat
    run x t (↑t-18980)=low m ∧
    run x t (↑t-18981)=upper m ∧
    run x t (↑t-18983)=third m ∧
    run x t (↑t-18986)=low (m/8) := by
  have h := (execute w p q).2
  change ∀i<13,frame (board w p q) _ (-↑(18974+i:Nat))=_ at h
  have e := bits (w.count true) (decision w (board w p q))
  rw [←h 6 (by decide),←h 7 (by decide),←h 9 (by decide),←h 12 (by decide)] at e
  simp only [Ruler.frame] at e
  dsimp only
  generalize tick w (decision w (board w p q))=t at e ⊢
  rw [show -↑(18974+6:Nat)+↑t=(↑t-18980:Int) by omega,
      show -↑(18974+7:Nat)+↑t=(↑t-18981:Int) by omega,
      show -↑(18974+9:Nat)+↑t=(↑t-18983:Int) by omega,
      show -↑(18974+12:Nat)+↑t=(↑t-18986:Int) by omega] at e
  exact e
end Dial.FourBit
end Product.Checker

end Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner
end Rule30.LampStop.Carrier29.Rim
