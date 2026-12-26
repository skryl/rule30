import Rule30.LampStopCarrier29RimQuarterDuetBridgeRouteRunnerBalanceFirst

/-! A parity-controlled stationary alarm. Preactivation
and the silent path use the same fixed receiver, without a test clock.
The program stream is arbitrary here. Fixed periodic programs follow. -/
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
set_option maxRecDepth 2600
set_option maxHeartbeats 1900000
set_option exponentiation.threshold 8192

namespace Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner
namespace Product.Balance
open Rearm (Machine West)

def pins (w : List Bool) :=
  List.replicate (42*w.length) true ++ copies 133 w ++ List.replicate (28*w.length) false
def count (w : List Bool) := 26*w.length+w.count true
def whenZero (w : List Bool) := 1025+14666*count w
def ray (w : List Bool) := 2+14666*count w

def row (v : Bits) (w : List Bool) (b : Bool) : Row := fun i =>
  if i≤ -2 then Wall.supplyAt 0 (feed v 0) (-i-2).toNat
  else Carrier29.board b (pins w) (i-↑(715*(pins w).length:Nat))

variable {v : Bits} {w : List Bool} {b : Bool} {t : Nat}

theorem length (w : List Bool) : (pins w).length=203*w.length := by
  simp only [pins,List.length_append,Rim.width,List.length_replicate]
  omega

theorem mass (w : List Bool) :
    3416*w.length+(pins w).count true=133*count w := by
  simp [pins,List.count_append,List.count_replicate,Rim.tally,count]
  omega

theorem boundary (v : Bits) (w : List Bool) (b : Bool) :
    West (row v w b) 2=Wall.supplyAt 0 (feed v 0) := by
  funext i
  change row v w b (-↑(2+i:Nat))=_
  rw [row,if_pos (by omega),show (-(-↑(2+i:Nat))-2:Int).toNat=i by omega]

theorem oneSite (v : Bits) (w : List Bool) (i : Int) :
    row v w true i=(if i=Tile.Board.pin (pins w) then false else row v w false i) ∧
    row v w false (Tile.Board.pin (pins w))=true := by
  have e := Carrier29.control (pins w) (i-↑(715*(pins w).length:Nat))
  constructor
  · by_cases f : i≤ -2
    · rw [if_neg (by unfold Tile.Board.pin;omega),row,row,if_pos f,if_pos f]
    simp only [row,if_neg f,e.1,
      show i-↑(715*(pins w).length:Nat)=8 ↔ i=Tile.Board.pin (pins w) by
        unfold Tile.Board.pin;omega]
  rw [row,if_neg (by unfold Tile.Board.pin;omega),Tile.Board.pin,Int.add_sub_cancel]
  exact e.2

theorem off (v : Bits) (w : List Bool) : Quiet (row v w false) 2 23 := by
  have y := Tile.Board.quiet Tile.Board.ordinary (length w)
  have h : ∀i≥(-1:Int),row v w false i=Tile.Board.seed Tile.Board.ordinary (pins w) false i := by
    intro i l
    rw [row,Tile.Board.seed,if_neg (by omega),if_neg (by omega)]
  intro i
  rw [←y i,Quad.Pulse.Beat.Toggle.trit,Quad.Pulse.Beat.Toggle.trit,
    Ruler.same h _ _ (by omega),Ruler.same h _ _ (by omega)]

theorem blank (v : Bits) (w : List Bool) (t : Nat) : ¬Tile.fires (run (row v w false) t) := by
  rw [Tile.located]
  exact Safe.excludes (fun r => (safe v 0 r).pre (p:=23) (k:=6) (by decide))
    (by decide) (boundary _ _ _) (off _ _) _ _ (by omega)

theorem arrival (v : Bits) (w : List Bool) :
    Arrival (row v w true) 2 23 (6+29*(133*count w)) := by
  rw [←mass]
  apply Meter.same (Tile.Board.active Tile.Board.ordinary (length w))
  intro i l
  rw [row,Tile.Board.seed,if_neg (by omega),if_neg (by omega)]

theorem launch (v : Bits) (w : List Bool) :
    Machine (frame (row v w true) 6) 2 (133*count w) (feed v 0) :=
  Rearm.common (by decide) (arrival _ _) (boundary _ _ _)

theorem reached (v : Bits) (w : List Bool) :
    Machine (frame (row v w true) (6+14666*count w)) (ray w) 0 (feed v (count w)) := by
  have u := countDown (launch v w) (Nat.le_refl _)
  rw [←Ruler.add,Nat.sub_self,Nat.mul_zero,Nat.zero_add] at u
  exact u

theorem onset (v : Bits) (w : List Bool) :
    Tile.first (row v w true) (whenZero w) := by
  constructor
  · rw [Tile.located]
    have y := reached v w
    rw [unfoldFeed] at y
    have z := alarm y
    rw [←Ruler.add,show 6+14666*count w+(1019+29*0)=whenZero w by unfold whenZero;omega,
      show ray w+1492=whenZero w+469 by unfold ray whenZero;omega] at z
    exact z
  intro i l
  rw [Tile.located]
  by_cases h : i<6
  · exact shield (fun r => (safe v 0 r).pre (p:=23) (k:=6) (by decide)) (by decide)
      (boundary _ _ _) (arrival v w).prior _ _ (by omega)
  have z := early (launch v w) (r:=i-6) (by unfold whenZero at l;omega)
  rw [←Ruler.add,show 6+(i-6)=i by omega,show 2+(473+(i-6))=i+469 by omega] at z
  exact z

theorem exactly (v : Bits) (w : List Bool) (b : Bool) (t : Nat) :
    Tile.first (row v w b) t ↔ b=true ∧ t=whenZero w := by
  constructor
  · intro f
    cases b with
    | false => exact (blank _ _ t f.1).elim
    | true =>
      have y := onset v w
      by_cases e : t=whenZero w
      · exact ⟨rfl,e⟩
      by_cases a : t<whenZero w
      · exact (y.2 t a f.1).elim
      exact (f.2 _ (by omega) y.1).elim
  rintro ⟨rfl,rfl⟩
  exact onset v w

end Product.Balance

end Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner
end Rule30.LampStop.Carrier29.Rim
