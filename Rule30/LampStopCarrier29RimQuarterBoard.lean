import Rule30.LampStopCarrier29RimQuarterRun
import Rule30.LampStopCarrier29RimQuarterGain0
import Rule30.LampStopCarrier29RimQuarterGain1
import Rule30.LampStopCarrier29RimQuarterSend0
import Rule30.LampStopCarrier29RimQuarterSend1

/-! The same initial register sends its corrected value through another
physical arithmetic operation, retaining the whole higher quotient. -/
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
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 2048

namespace Adjust.Quarter
open Rearm (Machine West)
open Field.Crystal (film Piece)
open Output (Script)

theorem gains (q : Nat) (b : Bool) :
    Piece (film bridge q (boosted b)) (film idle (q+(54+b.toNat)) (out b)) 4214 rail := by
  cases b
  · exact checkedGain0 _
  exact checkedGain1 _

theorem phaseGate (b d : Bool) :
    ∃cs,Field.Pair.Prime.parts (detail b) (prior d++marker b d) cs 498 (phaseBit d)=true := by
  cases b <;> cases d
  · exact ⟨_,accepts00⟩
  · exact ⟨_,accepts01⟩
  · exact ⟨_,accepts10⟩
  exact ⟨_,accepts11⟩

variable {x : Row} {n k : Nat} {s : RingScan.Tape} {d : Bool}

def mount (d : Bool) (s : RingScan.Tape) :=
  driver (Rec.concat (word (shift d)).testBit 498 s)

theorem first (h : Machine x n k (mount d s)) :
    Edge x (n+9219) 11 (contact k) (detail (odd k)) ∧
    Band x (n+9219) (shift d) ∧ West x (n+9717)=s := by
  obtain ⟨u,e⟩ := extend (s:=Rec.concat (word (shift d)).testBit 498 s) h (gains _ _)
  refine ⟨u,?_,?_⟩
  · intro i l
    change West x (n+9219) i=_
    rw [e,Rec.concat,if_pos l]
  rw [show West x (n+9717)=drop (West x (n+9219)) 498 by
        funext j;simp [West,drop,Nat.add_assoc];congr 1;omega,e,Rec.tail]

theorem attached (h : Machine x n k (mount d s)) :
    Edge x (n+9219) 11 (contact k) (detail (odd k)) ∧
    Report x (n+9717) d k ∧ West x (n+9717)=s := by
  obtain ⟨u,g,e⟩ := first h
  rw [show n+9717=n+9219+498 by omega]
  exact ⟨u,gate u (by omega) g (phaseGate _ _),e⟩

theorem uniform (s : RingScan.Tape) (i : Nat) (l : i<9219 ∨ 9717≤i) :
    mount false s i=mount true s i := by
  unfold mount driver Rec.concat
  split
  · rfl
  split
  · rfl
  rw [if_neg (by omega),if_neg (by omega)]

def load (w : List Bool) (u : Script) (d : Bool) (s : RingScan.Tape) :=
  Rearm.arm w (u.install (mount d s))

theorem read (w : List Bool) (u : Script) (d : Bool) (s : RingScan.Tape) :
    Report (frame (load w u d s) (Output.time w u)) (Output.cut w u+9717) d (Output.value w u) := by
  have a : Machine (frame (load w u d s) (Output.time w u))
      (Output.cut w u) (Output.value w u) (mount d s) := by
    rw [Output.time,Ruler.add]
    exact u.run (Rearm.arm_read _ _)
  exact (attached a).2.1

end Adjust.Quarter
end Rule30.LampStop.Carrier29.Rim
