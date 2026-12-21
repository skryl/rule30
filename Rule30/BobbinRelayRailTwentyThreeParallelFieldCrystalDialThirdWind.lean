import Rule30.BobbinRelayRailTwentyThreeParallelFieldCrystalDialThirdRun

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
The same two fixed exteriors work for every scale. Inputs a,b,c are
single independent raw cells and no other initial position changes.
Only k and the round number enter the read position and time.
-/

namespace Field.Crystal.Dial
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x s : Tape} {n i k t r l m w j : Nat} {u v z a b : Trace}

namespace Third
open Rule30.Grid.Revisit.Visit

def board (k : Nat) (a b c : Bool) := Quad.Pulse.Beat.Toggle.board (load quick k a b c)

theorem layout (k : Nat) (a b c : Bool) (z : Int) :
    board k a b c z=if z= -↑(Wire.pos quick k) then a else
      if z= -↑(pin quick (k+1)+1 : Nat) then b else
      if z= -↑(output quick k) then c else board k false false false z := by
  by_cases h : 0<z
  · simp [board,Quad.Pulse.Beat.Toggle.board,h,show z≠ -↑(Wire.pos quick k) by omega,
      show z≠ -(↑(pin quick (k+1))+1 : Int) by omega,show z≠ -↑(output quick k) by omega]
  rw [board,board,Quad.Pulse.Beat.Toggle.board,Quad.Pulse.Beat.Toggle.board,if_neg h,if_neg h,
    form quick k a b c]
  simp [show (-z).toNat=Wire.pos quick k ↔ z= -↑(Wire.pos quick k) by omega,
    show (-z).toNat=pin quick (k+1)+1 ↔ z= -↑(pin quick (k+1)+1 : Nat) by omega,
    show (-z).toNat=output quick k ↔ z= -↑(output quick k) by omega]

theorem exterior (k : Nat) (a b c : Bool) (z : Int) :
    (0<z → board k a b c z=Three.wind 4 z) ∧
    (z< -↑(output quick k) → board k a b c z=false) := by
  refine ⟨fun h=>if_pos h,?_⟩
  intro h
  rw [board,Quad.Pulse.Beat.Toggle.board,if_neg (by omega)]
  exact outside _ _ _ _ _ _ (by omega)

theorem physical (k l : Nat) (a b c : Bool) :
    Rule30.run (board k a b c) (due quick k l) (-↑(output quick k)+↑(due quick k l))=
      result quick k a b c := by
  let i := round quick k l+1
  have e : round quick k l≤i := by omega
  obtain ⟨h,d⟩ := Machine.Fixed.launch i false (load quick k a b c)
  have v : due quick k l≤12*i := by
    rw [due,show time quick (round quick k l)=12*round quick k l by rfl]
    unfold i
    cases later quick k <;> simp <;> omega
  obtain ⟨e₀,a₀⟩ := Quad.Pulse.Beat.Toggle.installed (load quick k a b c)
  have g := Quad.Pulse.Beat.Toggle.shadow e₀ h.pulses (d.trans a₀.symm) v
  exact (congrFun g (output quick k)).symm.trans (gate (qfeeds h.pulses) d e)

end Third

end Field.Crystal.Dial

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
