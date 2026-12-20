import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatTurnPulseCycle
import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatTurnPoll

/-!
Three adjacent literals p,x,y and a fixed zero between p and x
select the initial timer state. At p=1 the two data bits give the
carry and complemented sum of a binary half-adder.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Turn.Pulse
open Ruler (frame)
open Packet (Has agree evolve)
open Zero (Pending)
set_option maxHeartbeats 3100000
set_option maxRecDepth 12000

def init (p x y : Bool) : State := ⟨p,x,p ^^ x ^^ y,(p == x) && y⟩
def row (p x y : Bool) :=
  128*(upper >>> 2)+64*(!p).toNat+32*p.toNat+16*(x ^^ p).toNat+
    8*(y ^^ x).toNat+4*(result x y).toNat

def Loaded (z : Row) (s : State) (n : Nat) (v : Bool) :=
  At (frame z 12) 201 (128*n) v ∧ Has (frame (frame z 12) 102) 6 51 s.seed

theorem check : ∀p x y : Bool,
    let u := evolve (row p x y) 12
    agree 120 (u >>> 53) mask=true ∧
      (rotate u 102 >>> 2)=(init p x y).seed := by decide +kernel

variable {z : Row} {p x y v : Bool} {n : Nat}

theorem loadRow (h : Has z 4 197 (row p x y)) (g : Pending z 201 (charge n v) true) :
    Loaded z (init p x y) n v := by
  obtain ⟨f,e⟩ := check p x y
  have u := Dial.advance (b:=173) h 12 (by decide)
  have c : At (frame z 12) 201 (128*n) v := by
    refine ⟨?_,g.wait (T:=12) (by decide)⟩
    have r : Has (frame z 12) (201-144) 120 (evolve (row p x y) 12 >>> 53) := by
      intro i a
      rw [Nat.testBit_shiftRight,u _ (by omega),show (4:Int)+↑(53+i:Nat)=201-144+↑i by omega]
    exact r.replace (Nat.le_refl _) f
  have q := spin c (u:=evolve (row p x y) 12) (fun i r=>u i (by omega)) (Nat.le_refl 102)
  refine ⟨c,?_⟩
  intro i l
  rw [←e,Nat.testBit_shiftRight,q _ (by omega),show (4:Int)+↑(2+i:Nat)=6+↑i by omega]

theorem half (x y : Bool) :
    (init true x y).dir=(!(x ^^ y)) ∧ (init true x y).hi=(x && y) :=
  by cases x <;> cases y <;> decide

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Turn.Pulse
