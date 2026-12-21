import Rule30.LampStopCarrier29RimQuarterDuetBridgeQFree
import Rule30.LampStopCarrier29RimQuarterDuetBridgeWall

/-! One fixed western installation serves every input word.
All variable slots are to its east. The old register gets an exponential
scale by literal replication. The receiving command bank executes both
before and at departure, with no appointment supplied to the stock. -/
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
open Binary.Double (one)

def batches (h k : Nat) (w : List Bool) := rounds h k w.length
def slots (h k : Nat) (w : List Bool) :=
  copies (2^(h+k)) w++List.replicate (202*batches h k w) false
def count (w : List Bool) := 3416*w.length+w.count true
def blank : RingScan.Tape := fun _ => false
def source (fire : Bool) (s : RingScan.Tape) (v : List Bool) : Row := fun i =>
  if i≤ -2 then Wall.supplyAt 0 s (-i-2).toNat
  else Carrier29.board fire v (i-↑(715*v.length:Nat))
def board (fire : Bool) (h k : Nat) (b : Bool) (ds : List Bool) (q : Bank) (w : List Bool) :
    Row := fun i =>
  if i<1-↑(2+2*k:Nat) then false
  else source fire (contact b ds q blank) (slots h k w) i
def live (fire : Bool) (h k : Nat) (b : Bool) (ds : List Bool) (q : Bank) (w : List Bool) :=
  frame (board fire h k b ds q w) 6

theorem length (h k : Nat) (w : List Bool) :
    (slots h k w).length=0+203*batches h k w := by
  rw [slots,List.length_append,List.length_replicate,Rim.width,batches,rounds]
  omega

theorem weight (h k : Nat) (w : List Bool) :
    3416*batches h k w+(slots h k w).count true=rounds h k (count w) := by
  rw [slots,List.count_append,Rim.tally]
  simp only [List.count_replicate]
  unfold batches rounds count
  rw [Nat.mul_add,Nat.mul_left_comm (2^(h+k)) 3416]
  simp

variable (h k : Nat) (b : Bool) (ds : List Bool) (q : Bank) (w : List Bool)

theorem common (f g : Bool) (v : List Bool) (i : Int) (e : i≤ -2) :
    board f h k b ds q w i=board g h k b ds q v i := by
  simp only [board,source,if_pos e]

theorem west (f : Bool) (i : Int) (l : i<1-↑(2+2*k:Nat)) :
    board f h k b ds q w i=false := if_pos l

theorem east (f : Bool) (i : Int) (l : 19+↑(715*(slots h k w).length:Nat)≤i) :
    board f h k b ds q w i=Wall.eastern 0 i := by
  rw [board,if_neg (by omega),source,if_neg (by omega),Carrier29.board,if_pos (by omega),
    Carrier29.tip,if_neg (by omega),Wall.eastern,Carrier29.east,Carrier29.east,length]
  rw [length] at l
  rw [show (i-↑(715*(0+203*batches h k w):Nat)+1).toNat%35=
      ((i-↑(715*0:Nat)+1)%35).toNat%35 by omega]

theorem active :
    Partial (live true h k b ds q w) 2 (rounds h k (count w)) (contact b ds q blank) (2*k) := by
  have g := Wall.launchFrom (contact b ds q blank) _ (length h k w)
  rw [weight] at g
  refine restrict ?_ g
  intro i l
  exact if_neg (by omega)

theorem pulse (i : Nat) (l : i≤rounds h k (count w)) :
    bit (frame (live true h k b ds q w) (29*i)) 2=decide (i=rounds h k (count w)) :=
  (active h k b ds q w).first _ l

theorem onTime (e : k<2^h) {i u : Nat} (l : i≤count w) (f : need ds q u≤2*k) :
    let x := board true h k b ds q w
    let t := 6+atTime h k i
    let d := decide (i=count w)
    run x t (↑t-1)=d ∧ run x (t+2) (↑t-3)=one d b ∧
    Partial (frame x (6+next h k i ds q)) (6+Binary.Nand.widthAt ds q)
      (Bridge.code false (Binary.Nand.tally ds q (one d b))) blank u := by
  have y := released (active h k b ds q w) e l f
  dsimp only [live,Rapid.bit] at y
  rw [←Ruler.add,←Ruler.add,←Ruler.add,←Nat.add_assoc 6 (atTime h k i) 2] at y
  dsimp only
  rw [Ruler.frame,Ruler.frame] at y
  rw [show ↑(6+atTime h k i:Nat)-1=(1:Int)-↑(2:Nat)+↑(6+atTime h k i:Nat) by omega,
    show ↑(6+atTime h k i:Nat)-3=(1:Int)-↑(2+4:Nat)+↑(6+atTime h k i+2:Nat)
      by omega]
  exact y

end Adjust.Quarter.Duet.Bridge.Rings.Free
end Rule30.LampStop.Carrier29.Rim
