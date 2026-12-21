import Rule30.LampStopCarrier29RimQuarterDuetBridgeQBoard

/-! An unchanged western machine executes forever on the
quiet branch. A single initial site selects between that branch and
the unbounded but finite input delay. The recurring observations are
moving-ray operations, with no claim of stationary halting. -/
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

namespace Adjust.Quarter.Duet.Bridge.Rings.Free
open Rearm (West)
open Rapid (bit)

variable (h k : Nat) (b : Bool) (ds : List Bool) (q : Bank) (w : List Bool)

def control (h k : Nat) (w : List Bool) : Int := 8+↑(715*(slots h k w).length:Nat)

theorem switch (i : Int) :
    board true h k b ds q w i=
      (if i=control h k w then false else board false h k b ds q w i) ∧
    board false h k b ds q w (control h k w)=true := by
  have f := Carrier29.control (slots h k w) (i-↑(715*(slots h k w).length:Nat))
  constructor
  · by_cases e : i≤ -2
    · rw [if_neg (by unfold control;omega)]
      exact common h k b ds q w true false w _ e
    have p : ¬i<1-↑(2+2*k:Nat) := by omega
    simp only [board,if_neg p,source,if_neg e,f.1,
      show i-↑(715*(slots h k w).length:Nat)=8 ↔ i=control h k w by unfold control;omega]
  rw [board,if_neg (by unfold control;omega),source,if_neg (by unfold control;omega),
    control,Int.add_sub_cancel]
  exact f.2

theorem off (t : Nat) :
    trit (board false h k b ds q w) 2 t=Carrier29.clock (23+t) := by
  let v := slots h k w
  let y := Sensor.translate (Carrier29.board false v) (-↑(715*v.length:Nat))
  have e : ∀i≥(-1:Int),board false h k b ds q w i=y i := by
    intro i l
    unfold y
    rw [board,if_neg (by omega),source,if_neg (by omega),Sensor.translate,Int.sub_eq_add_neg]
  have g := Carrier29.silent v []
  rw [List.append_nil,Carrier29.port] at g
  have u : trit (board false h k b ds q w) 2 t=trit y 2 t := by
    rw [Quad.Pulse.Beat.Toggle.trit,Quad.Pulse.Beat.Toggle.trit,
      Ruler.same e _ _ (by omega),Ruler.same e _ _ (by omega)]
  rw [u,Wall.translate,g t]
  apply clock_congr
  unfold Carrier29.offset v
  rw [length]
  omega

theorem quiet : Quiet (live false h k b ds q w) 2 0 := by
  intro t
  have g := off h k b ds q w (6+t)
  rw [Quad.Pulse.Beat.Toggle.trit,Ruler.add] at g
  exact g.trans (clock_congr (by omega))

theorem initial :
    Agree (West (live false h k b ds q w) 2) (contact b ds q blank) (2*k) := by
  let x := board false h k b ds q w
  let s := contact b ds q blank
  have y : Agree (West x 2) (Wall.supplyAt 0 s) (2*k) := by
    intro i l
    change x (-↑(2+i:Nat))=_
    rw [show x=board false h k b ds q w from rfl,board,if_neg (by omega),source,
      if_pos (by omega),show (-(-↑(2+i:Nat))-2:Int).toNat=i by omega]
  have z := localCopy y
  let u := complete x 2 (Wall.supplyAt 0 s)
  have a : Shows u 2 (Rearm.carrier 23 6) := by
    intro i l
    simp only [Rearm.carrier,List.getElem_map,List.getElem_range]
    have v := off h k b ds q w i
    rw [Quad.Pulse.Beat.Toggle.trit,←Ruler.same z _ _ (by omega),←Ruler.same z _ _ (by omega)]
    exact v
  have r : West (frame u 6) 2=s := Rearm.release (by decide) a (completed _ _ _)
  intro i l
  change frame x 6 (-↑(2+i:Nat))=_
  exact (Ruler.same z 6 _ (by omega)).trans (congrFun r i)

theorem forever (e : k<2^h) {u : Nat} (f : need ds q u≤2*k) (i : Nat) :
    let x := live false h k b ds q w
    let t := atTime h k i
    bit (frame x t) 2=false ∧ bit (frame x (t+2)) 6=true ∧
    Partial (frame x (next h k i ds q)) (6+Binary.Nand.widthAt ds q)
      (Bridge.code false (Binary.Nand.tally ds q true)) blank u := by
  let x := live false h k b ds q w
  let t := atTime h k i
  have a : ∀j,trit x 2 j=Carrier29.clock j := by
    intro j
    simpa only [Nat.zero_add] using quiet h k b ds q w j
  have r : bit (frame x t) 2=false := by
    rw [←Rapid.reads,Quad.Pulse.Beat.Toggle.trit,Ruler.origin]
    have g := a t
    rw [clock_congr (show t%29=0%29 by unfold t atTime;omega)] at g
    exact congrArg Carry.bit g
  have y := Cycles.restored (q:=Carrier29.clock) (p:=29) (x:=x) (n:=2)
    (fun _ => clock_congr (by omega)) e i (fun j _ => a j)
  have c : Agree (West (frame x t) 2) (contact b ds q blank) (need ds q u) := by
    intro j l
    have m := Nat.lt_of_lt_of_le l f
    exact (y _ m).trans (initial h k b ds q w _ m)
  have g := limited c
  have m : Strip (frame x t) 2 4 (Q.code b) := by
    intro j l
    rw [c _ (by unfold need at *;omega),contact,Q.load,Rearm.prep,Rec.concat,if_pos l]
  have y := (Q.act m).2
  rw [←Ruler.add,r] at y
  rw [←Ruler.add,r,←Nat.add_assoc] at g
  exact ⟨r,y,g⟩

end Adjust.Quarter.Duet.Bridge.Rings.Free
end Rule30.LampStop.Carrier29.Rim
