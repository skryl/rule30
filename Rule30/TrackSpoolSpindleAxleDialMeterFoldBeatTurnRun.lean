import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatTurnTrain

/-!
The whole literal board. The only occurrences of the two input bits
are the single cells at sites 8 and 7. All source and controller
coefficients are independent of those inputs.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Turn
open Ruler (frame)
open Packet (Has trit evolve agree)
open LampStop.Borrow.Toggle
set_option maxHeartbeats 1900000
set_option maxRecDepth 5500

def lead := 0xe7bf9ef27bc9e7bc9ef27bc5c78774f063d1ed8a74e0f159
def pads (n : Nat) (v : Bool) := 1024*n+v.toNat+1
def source (n : Nat) (v : Bool) : Row := fun i=>
  if i<201 then lead.testBit (i-9).toNat else tail (pads n v) (i-201).toNat
def board (w : Row) (n : Nat) (v x y : Bool) := load (source n v) w x y
def bits (x y : Bool) := 1+2*y.toNat+4*x.toNat
def preBits (x y : Bool) := Plan.Packed.join 1 3 (bits x y) (Plan.Packed.join 1 192 lead 3)

theorem prefixCheck : ∀x y : Bool, agree 197 (Plan.Packed.join 1 2 0 (evolve (preBits x y) 1))
    (word x y (result x y))=true := by decide +kernel
theorem seam : ∀x y a : Bool, agree 24 (word x y a >>> 173) (Weighted.seam 0)=true :=
  by decide +kernel

variable {z : Row} {x y a v : Bool} {n : Nat}

theorem train (w : Row) (n : Nat) (v x y : Bool) :
    Pre (board w n v x y) 201 (pads n v) := by
  intro i
  rw [board,load,if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),
    source,if_neg (by omega),show ((201:Int)+↑i-201).toNat=i by omega]

theorem raw (w : Row) (n : Nat) (v x y : Bool) :
    Has (board w n v x y) 6 197 (preBits x y) := by
  have u : Has (board w n v x y) 6 3 (bits x y) := by
    intro i r
    rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl <;>
      cases x <;> cases y <;> rfl
  have t : Has (board w n v x y) 9 192 lead := by
    intro i r
    rw [board,load,if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),
      source,if_pos (by omega),show ((9:Int)+↑i-9).toNat=i by omega]
  have h := (train w n v x y).first
  rw [if_neg (by unfold pads;omega)] at h
  exact u.append (m:=194) (b:=Plan.Packed.join 1 192 lead 3) (t.append (m:=2) (b:=3) h)

theorem wordAt (w : Row) (n : Nat) (v x y : Bool) :
    Has (frame (board w n v x y) 1) 4 197 (word x y (result x y)) := by
  have p := launch (source n v) w x y
  have u : Has (frame (board w n v x y) 1) 4 2 0 := by
    intro i e
    rw [frame,board,p.west _ (by omega)]
    have r := Contact.packed w (125+i) (by omega)
    rw [show (-120:Int)+↑(125+i:Nat)=4+↑i+↑(1:Nat) by omega] at r
    rw [r]
    rcases (show i=0 ∨ i=1 by omega) with rfl|rfl <;> rfl
  have t := Dial.advance (b:=195) (raw w n v x y) 1 (by decide)
  exact (u.append (m:=195) (b:=evolve (preBits x y) 1) t).replace
    (Nat.le_refl _) (prefixCheck _ _)

theorem border (h : Has z 4 197 (word x y a)) : Border z 201 := by
  have u : Has z (201-24) 24 (word x y a >>> 173) := by
    intro i l
    rw [Nat.testBit_shiftRight,h _ (by omega),show (4:Int)+↑(173+i:Nat)=201-24+↑i by omega]
  exact u.replace (Nat.le_refl _) (seam x y a)

theorem input (w : Row) (n : Nat) (v x y : Bool) :
    Input (frame (board w n v x y) 1) x y (result x y) n v := by
  have f := wordAt w n v x y
  refine ⟨f,?_⟩
  rw [show charge n v=12*pads n v by unfold charge pads wait;omega]
  exact (train w n v x y).pending (border f)

theorem east (w : Row) (n : Nat) (v x y : Bool) :
    Pulse.Blank (board w n v x y) (217+20*↑(pads n v)) := by
  intro i l
  have e := train w n v x y (i-201).toNat
  rw [show (201:Int)+↑(i-201).toNat=i by omega] at e
  exact e.trans (blank (by omega))

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Turn
