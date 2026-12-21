import Rule30.LampStopCarrier29RimLow
import Rule30.LampStopCarrier29RimHigh
import Rule30.LampStopCarrier29RimLift
import Rule30.LampStopCarrier29RimWave

/-! Split an arbitrary 29-period count into a 58-period quotient and a physical low digit. -/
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

def first (D k : Nat) := D+58*(k/2)

variable {x : Row} {n p u D k : Nat}

theorem inputPulses (a : Arrival x n p (D+29*k))
    (g : Shows (frame x (D+29*k)) n (stage 5)) :
    Shows (frame x (first D k)) n (pulses (odd k)) := by
  have atime : first D k+29*(k%2)=D+29*k := by unfold first;omega
  have f := a.aligned
  by_cases b : k%2=1
  · rw [odd,decide_eq_true b,pulses,if_pos rfl]
    intro i l
    simp only [List.length_append,List.length_map,List.length_range] at l
    by_cases r : i<29
    · rw [List.getElem_append_left (by simp;omega),List.getElem_map,List.getElem_range,
        Quad.Pulse.Beat.Toggle.trit,←Ruler.add]
      exact (a.prior _ (by omega)).trans (clock_congr (by omega))
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 29≤i)
    rw [List.getElem_append_right (by simp),Quad.Pulse.Beat.Toggle.trit,←Ruler.add,
      ←Nat.add_assoc,show first D k+29=D+29*k by omega]
    simp only [List.length_map,List.length_range,Nat.add_sub_cancel_left]
    have z := g j (by omega)
    rw [Quad.Pulse.Beat.Toggle.trit,←Ruler.add] at z
    exact z
  rw [odd,decide_eq_false b,show first D k=D+29*k by omega]
  exact g

theorem divide (l : 2≤n) (a : Arrival x n p (D+29*k)) (e : (u+D)%58=0)
    (g : Shows (frame x (D+29*k)) n (stage 5)) (s : Slot x n u .divider) :
    Edge x (n+1835) (u+4) (first D k+1446) (burst (odd k)) := by
  have f := a.aligned
  have r : (u+first D k)%58=0 := by unfold first;omega
  have h : ∀i<first D k,trit x n i=Plate.divider.input (u+i) := by
    intro i b
    unfold first at b
    exact (a.prior _ (by omega)).trans (clock_congr (by omega))
  have q : ∃cs, Field.Pair.Prime.parts (pulses (odd k)) (dividerOut (odd k)) cs
      1835 Plate.divider.start=true := by
    cases odd k
    · exact okLow
    exact okHigh
  have y := (s.sync h r).route l (inputPulses a g) q
  exact rise (j:=4) (d:=1446) (p:=u+4) (s.broadcast h) (by omega) (by decide) y

theorem stillDivider (a : Quiet x n p) (s : Slot x n u .divider) (e : p%29=u%29) :
    ∀t,trit x (n+1835) t=mode (u+4+t) := by
  intro t
  exact s.broadcast (t:=t+1) (fun r _ => (a r).trans (clock_congr (by omega))) t (by omega)

end Rule30.LampStop.Carrier29.Rim
