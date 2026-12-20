import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatTurnTempoCycle
import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatTurnPoll

/-!
The initial control state needs three independent adjacent literal
cells plus one of two clock headers. The waiting time and final bit
are properties of the eastern program. Neither occurs in the header.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Turn.Tempo
open Ruler (frame)
open Packet (Has agree evolve)
open Zero (Pending)
set_option maxHeartbeats 5400000
set_option maxRecDepth 12000

def header (s : Pulse.State) :=
  4*(0xe203887e21f8e21f887e21b1a3245c62d16893714680c000+
    (if s.en then 0xb0 else 0x3f0)+4*(s.en == s.lo).toNat+
    2*s.dir.toNat+(s.hi ^^ (s.en && !s.dir)).toNat)
def full (s : Pulse.State) := Plan.Packed.join 1 173 (header s) (Weighted.seam 0)
def init (p x y a : Bool) : Pulse.State := ⟨p,p == x,y,a ^^ (p && !y)⟩
def patch (z : Row) (s : Pulse.State) : Row := fun i=>
  if i<4 then false else if i<177 then (header s).testBit (i-4).toNat else z i
def Loaded (z : Row) (s : Pulse.State) (n : Nat) (v : Bool) :=
  At (frame z 12) 201 (128*n) v ∧ Has (frame (frame z 12) 102) 6 51 (seed s)

theorem check : ∀p b d a : Bool,
    let s : Pulse.State := ⟨p,b,d,a⟩
    let u := evolve (full s) 12
    agree 120 (u >>> 53) mask=true ∧
      (rotate u 102 >>> 2)=seed s := by decide +kernel

variable {z : Row} {s : Pulse.State} {v : Bool} {n : Nat}

theorem row (h : Has z 4 197 (full s)) (g : Pending z 201 (charge n v) true) :
    Loaded z s n v := by
  obtain ⟨f,e⟩ := check s.en s.lo s.dir s.hi
  have u := Dial.advance (b:=173) h 12 (by decide)
  have c : At (frame z 12) 201 (128*n) v := by
    refine ⟨?_,g.wait (T:=12) (by decide)⟩
    have r : Has (frame z 12) (201-144) 120 (evolve (full s) 12 >>> 53) := by
      intro i a
      rw [Nat.testBit_shiftRight,u _ (by omega),show (4:Int)+↑(53+i:Nat)=201-144+↑i by omega]
    exact r.replace (Nat.le_refl _) f
  have q := spin c (u:=evolve (full s) 12) (fun i r=>u i (by omega)) (Nat.le_refl 102)
  refine ⟨c,?_⟩
  intro i l
  change rotate (evolve (full s) 12) 102 >>> 2 = seed s at e
  rw [←e,Nat.testBit_shiftRight,q _ (by omega),show (4:Int)+↑(2+i:Nat)=6+↑i by omega]

theorem east (z : Row) (s : Pulse.State) : Agree (patch z s) z 177 := by
  intro i r
  rw [patch,if_neg (by omega),if_neg (by omega)]

theorem ready (g : Pending z 201 (charge n v) true) (s : Pulse.State) :
    Loaded (patch z s) s n v := by
  have a : Pending (patch z s) 201 (charge n v) true := g.east (east z s)
  have b : Has (patch z s) 4 173 (header s) := by
    intro i l
    rw [patch,if_neg (by omega),if_pos (by omega),show ((4:Int)+↑i-4).toNat=i by omega]
  have c : Border (patch z s) 201 := by simpa [Ruler.origin] using a.1 0 (by omega)
  exact row (b.append (m:=24) (b:=Weighted.seam 0) c) a

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Turn.Tempo
