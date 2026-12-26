import Rule30.LampStopCarrier29RimQuarterDuetBridgeRouteRunnerCheckerRead

/-! An explicit board between a fixed period-35 right
tail and a completely free western tape. The converter and two
padding slots do not depend on the input word or the future count. -/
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
def form (w : List Bool) := w ++ List.replicate (202*w.length) false
def amount (w : List Bool) := 3416*w.length+w.count true
def total (w : List Bool) := 982+date (amount w)
def initial := phaseAt converter 0 4%2^589
def pads (i : Nat) := Carrier29.cells [false,false] 23 i
def seed (w : List Bool) (s : RingScan.Tape) (b : Bool) : Row := fun i =>
  if i≤ -2021 then s (-i-2021).toNat
  else if i≤ -1432 then initial.testBit (-i-1432).toNat
  else if i≤ -2 then pads (-i-2).toNat
  else Carrier29.board b (form w) (i-↑(715*(form w).length:Nat))

theorem length (w : List Bool) : (form w).length=203*w.length := by simp [form];omega

theorem count (w : List Bool) : (form w).count true=w.count true := by
  simp [form,List.count_append,List.count_replicate]

theorem right (w : List Bool) (s : RingScan.Tape) (b : Bool) (i : Int)
    (e : 19+↑(715*(form w).length:Nat)≤i) :
    seed w s b i=Wall.eastern 0 i := by
  rw [←Tile.Board.right Tile.Board.ordinary b (length w) i e,seed,Tile.Board.seed,
    if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega)]

theorem west (w : List Bool) (s : RingScan.Tape) (b : Bool) : West (seed w s b) 2021=s := by
  funext i
  change seed w s b (-↑(2021+i:Nat))=_
  rw [seed,if_pos (by omega),show (-(-↑(2021+i:Nat))-2021:Int).toNat=i by omega]

theorem dawn (w : List Bool) (s : RingScan.Tape) (b : Bool) :
    Strip (seed w s b) 1432 589 initial := by
  intro i l
  change seed w s b (-↑(1432+i:Nat))=_
  rw [seed,if_neg (by omega),if_pos (by omega),
    show (-(-↑(1432+i:Nat))-1432:Int).toNat=i by omega]

theorem pair (w : List Bool) (s : RingScan.Tape) (b : Bool) :
    Packed (seed w s b) 2 23 [false,false] := by
  refine ⟨?_,?_,trivial⟩
  · intro i l
    rw [seed,if_neg (by omega),if_neg (by omega),if_pos (by omega),
      show (-(-↑(2+i:Nat))-2:Int).toNat=i by omega,pads,Carrier29.cells,if_pos l]
  intro i l
  rw [seed,if_neg (by omega),if_neg (by omega),if_pos (by omega),
    show (-(-↑(2+715+i:Nat))-2:Int).toNat=715+i by omega,pads,Carrier29.cells,
    if_neg (by omega),Nat.add_sub_cancel_left,Carrier29.cells,if_pos l]

theorem openingAt (w : List Bool) (s : RingScan.Tape) :
    Arrival (seed w s true) 2 23 (6+29*amount w) := by
  have a := Tile.Board.active Tile.Board.ordinary (length w)
  rw [count] at a
  apply Meter.same a
  intro i l
  rw [seed,Tile.Board.seed,if_neg (by omega),if_neg (by omega),
    if_neg (by omega),if_neg (by omega)]

theorem warmed (w : List Bool) (s : RingScan.Tape) :
    Arrival (seed w s true) 1432 4 (982+29*amount w) ∧
    Shows (frame (seed w s true) (982+29*amount w)) 1432 (stage 2) := by
  have a := openingAt w s
  have d := pair w s true
  have y : Arrival (seed w s true) 1432 33 (982+29*amount w) := by
    have h := (a.through (u:=[false,false]) (v:=[]) (by decide) d).1
    rw [show Carrier29.cost [false,false]=976 by decide,
      show 6+29*amount w+976=982+29*amount w by omega] at h
    exact h
  have f := Rim.amplify (i:=0) (r:=2) (by decide) a.active (a.packed d) (by decide)
  rw [←Ruler.add,show 6+29*amount w+488*2=982+29*amount w by omega] at f
  refine ⟨⟨by omega,?_,y.active⟩,f⟩
  intro i l
  exact (y.prior _ l).trans (clock_congr (by omega))

theorem first54 : phaseAt initial 4 54%2^589=converter ∧
    emit 589 (Rearm.carrier 4 54) initial=wave 54 := by constructor <;> decide +kernel
end Product.Checker

end Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner
end Rule30.LampStop.Carrier29.Rim
