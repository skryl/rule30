import Rule30.LampStopCarrier29RimFixed

/-! First occurrence of one clock-free detector. Its two live forms are parity and its
complement, selected by a further independent operand. -/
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

def straight (w : List Bool) (b : Bool) := copies 70 w ++ b :: List.replicate 21 false

theorem straight_size (w : List Bool) (b : Bool) : (straight w b).length=70*w.length+22 := by
  simp [straight,width]

theorem straight_count (w : List Bool) (b : Bool) : (straight w b).count true=70*w.count true+b.toNat := by
  cases b <;> simp [straight,tally]

theorem contact (w : List Bool) (b : Bool) : position (straight w b)=0 := by
  rw [phaseLaw,straight_size,straight_count]
  cases b <;> simp only [Bool.toNat_true,Bool.toNat_false] <;> omega

theorem elapsed (w : List Bool) (b : Bool) :
    reportAt (straight w b)=61235+142984*w.length+8497*w.count true := by
  unfold reportAt sector
  rw [timeLaw,straight_size,straight_count]
  cases b <;> simp only [Bool.toNat_true,Bool.toNat_false] <;> omega

theorem value (w : List Bool) (b : Bool) :
    run (anchored true (straight w b)) (reportAt (straight w b)) 0=(b ^^ odd (w.count true)) := by
  have h := payload (straight w b)
  rw [contact,straight_count] at h
  rw [←show (-↑(0:Nat):Int)=0 by rfl,h]
  have a : odd (70*w.count true+b.toNat)=b := by
    cases b <;> simp [odd,show (70*w.count true)%2=0 by omega,show (70*w.count true+1)%2=1 by omega]
  have c : odd ((70*w.count true+b.toNat)/2)=odd (w.count true) := by
    unfold odd
    rw [show (70*w.count true+b.toNat)/2%2=w.count true%2 by
      cases b <;> simp only [Bool.toNat_true,Bool.toNat_false] <;> omega]
  rw [a,c,show odd (0/2)=false by decide,Bool.xor_false]

/-- Both possible signals are just fixed raw patterns. The site-0 state records the answer. -/
def First (x : Row) (t : Nat) (d : Bool) :=
  signal (run x t) 0 ∧ run x t 0=d ∧ ∀r<t,¬signal (run x r) 0

theorem event (w : List Bool) (b : Bool) :
    First (anchored true (straight w b)) (61235+142984*w.length+8497*w.count true)
      (b ^^ odd (w.count true)) := by
  rw [←elapsed w b]
  exact ⟨(oneReport _ _).mpr (contact w b).symm, value w b,fun _ h => noEarlier h 0⟩

def wire (w : List Bool) (b : Bool) := straight (fill w 29) b

theorem common (fire : Bool) (w : List Bool) (b : Bool) :
    Fixed (anchored fire (wire w b)) 22 (wire w b).length := by
  apply exterior
  have h := (fill_size w 29 (by decide)).1
  rw [wire,straight_size]
  omega

theorem receive (w : List Bool) (b : Bool) :
    First (anchored true (wire w b)) (61235+142984*(fill w 29).length+8497*w.count true)
      (b ^^ odd (w.count true)) := by
  have e := event (fill w 29) b
  rw [fill_count] at e
  exact e

end Rule30.LampStop.Carrier29.Rim
