import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatTurnStock

/-!
The one-step preimage works for every finite eastern source.
Seven fixed output sites force the one high input needed next to
the two independent data cells.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Turn.Stock
open Ruler (frame)
open Packet (Has)
open HiddenTile.Restart (under realized)
open Zero (Pending)
set_option maxHeartbeats 1400000
set_option maxRecDepth 4600

def prime (z : Row) (e : Int) : Row := fun i=>
  if i<e+1 then under (fun _=>0) (e+2) 1 (view z (-1)) i else false
def dress (z : Row) : Row := fun i=> if i<201 then upper.testBit (i-9).toNat else z i
def rolled (z : Row) (e : Int) := prime (dress z) e

variable {z : Row} {e : Int} {n : Nat} {v : Bool}

theorem restored (h : Pulse.Blank z e) : frame (prime z e) 1=z := by
  have p := realized (x:=prime z e) (t:=0) (d:=1) (j:=e+2) (c:=fun _=>0)
    (y:=view z (-1)) (fun _ l=>if_pos (by omega)) (by
      intro t l i a
      rw [show t=0 by omega,Ruler.frame,Rule30.run,prime,if_neg (by omega)]
      rcases (show i=0 ∨ i=1 by omega) with rfl|rfl <;> rfl)
  funext i
  by_cases l : i<e+1
  · rw [frame,show (1:Nat)=0+1 by rfl,p _ (by omega),view,
      show (-1:Int)+(i+↑(0+1:Nat))=i by omega]
  rw [h i (by omega),frame,Rule30.run,Rule30.run,step,
    prime,if_neg (by omega),prime,if_neg (by omega),prime,if_neg (by omega)]
  rfl

theorem lock : ∀a b c d f g i j k : Bool,
    localRule a b c=true → localRule b c d=true → localRule c d f=true →
    localRule d f g=false → localRule f g i=false → localRule g i j=true →
    localRule i j k=false → a=true := by decide +kernel

theorem rewound (h : Pulse.Blank z e) (l : 201≤e) : frame (rolled z e) 1=dress z := by
  apply restored
  intro i a
  rw [dress,if_neg (by omega),h _ a]

theorem firstHigh (h : Pulse.Blank z e) (l : 201≤e) : rolled z e 9=true := by
  have p (i : Int) := congrFun (rewound h l) i
  exact lock (rolled z e 9) (rolled z e 10) (rolled z e 11) (rolled z e 12) (rolled z e 13)
    (rolled z e 14) (rolled z e 15) (rolled z e 16) (rolled z e 17)
    (p 9) (p 10) (p 11) (p 12) (p 13) (p 14) (p 15)

theorem clock (h : Pending z 201 (charge n v) true) :
    Pending (dress z) 201 (charge n v) true := by
  apply h.east
  intro i l
  rw [dress]
  split
  next r =>
    have t : Border z 201 := by simpa [Ruler.origin] using h.1 0 (by omega)
    have b := t (i-177).toNat (by omega)
    rw [show (201:Int)-24+↑(i-177).toNat=i by omega] at b
    rw [←b,show (i-9).toNat=168+(i-177).toNat by omega,←Nat.testBit_shiftRight]
    rfl
  rfl

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Turn.Stock
