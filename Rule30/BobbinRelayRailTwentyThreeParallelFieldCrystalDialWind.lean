import Rule30.BobbinRelayRailTwentyThreeParallelFieldCrystalDialWireLoop
import Rule30.GridRevisitVisitQuadPulseBeatWind

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
A single periodic eastern half-line supplies every epoch forever.
The two variable cells are at explicitly distinct sites. The output
runs on a fixed ray, so its site moves with time.
-/

namespace Field.Crystal.Dial
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x s : Tape} {n i k t r l m w j : Nat} {u v z a b : Trace}

namespace Wire
open Rule30.Grid.Revisit.Visit

def board (k : Nat) (a b : Bool) := Quad.Pulse.Beat.Toggle.board (load quick k a b empty)

theorem period (k : Nat) (a b : Bool) (z : Int) (hz : 0<z) :
    board k a b (z+20)=board k a b z := by
  rw [board,Quad.Pulse.Beat.Toggle.board,Quad.Pulse.Beat.Toggle.board,if_pos (by omega),if_pos hz]
  unfold Three.wind Three.phaseBit
  rw [show (z+20-1).toNat%20=(z-1).toNat%20 by omega]

theorem blank (k : Nat) (a b : Bool) (z : Int) (hz : z< -↑(pin quick (k+1))) :
    board k a b z=false := by
  rw [board,Quad.Pulse.Beat.Toggle.board,if_neg (by omega),load,Rec.concat,if_neg (by omega),Rec.concat,if_neg (by omega)]
  rfl

theorem two (k : Nat) (a b : Bool) (z : Int) :
    board k a b z=if z= -↑(pos quick k) then a else
      if z= -↑(pin quick (k+1)) then b else board k false false z := by
  by_cases h : 0<z
  · simp [board,Quad.Pulse.Beat.Toggle.board,h,show z≠ -↑(pos quick k) by omega,show z≠ -↑(pin quick (k+1)) by omega]
  rw [board,board,Quad.Pulse.Beat.Toggle.board,Quad.Pulse.Beat.Toggle.board,if_neg h,if_neg h,layout quick k a b]
  simp [show (-z).toNat=pos quick k ↔ z= -↑(pos quick k) by omega,
    show (-z).toNat=pin quick (k+1) ↔ z= -↑(pin quick (k+1)) by omega]

theorem project (s : Tape) (i j : Nat) :
    Rule30.run (Quad.Pulse.Beat.Toggle.board s) (12*i) (-↑j+↑(12*i : Nat))=applyAt quick i s j := by
  obtain ⟨e,g⟩ := Quad.Pulse.Beat.Toggle.installed s
  have h := Quad.Pulse.Beat.Toggle.clock e i
  rw [g] at h
  exact congrFun h j

theorem physical (k l : Nat) (a b c : Bool) :
    let t := 12*tick quick k l c
    Rule30.run (board k a b) t (-↑(pin quick (k+1))+↑t)=
      (b ^^ ((a ^^ polarity quick k) && c)) := by
  obtain ⟨h,d⟩ := Machine.Fixed.launch (tick quick k l c) false (load quick k a b empty)
  have g := gate (qfeeds h.pulses) d l c (Nat.le_refl _)
  have v := arrive (qfeeds h.pulses) (Nat.le_refl _) d
  have m := congrFun v (pin quick (k+1))
  exact (project _ _ _).trans (m.symm.trans g)

end Wire

end Field.Crystal.Dial

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
