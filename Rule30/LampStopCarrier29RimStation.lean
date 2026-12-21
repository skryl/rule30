import Rule30.LampStopCarrier29RimBoard

/-! A fixed observation window on a concrete initial row.
Neither check needs an estimate of the arrival time. -/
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

def origin (w : List Bool) : Int := -↑(mouth w)-1

def anchored (fire : Bool) (w : List Bool) : Row := fun j => install fire w (j+origin w)

theorem shifted (fire : Bool) (w : List Bool) (t : Nat) (j : Int) :
    run (anchored fire w) t j=run (install fire w) t (j+origin w) := by
  induction t generalizing j with
  | zero => rfl
  | succ t ih =>
    rw [run,run,Rule30.step,Rule30.step,ih,ih,ih,
        show j-1+origin w=j+origin w-1 by omega,show j+1+origin w=j+origin w+1 by omega]

theorem arrived (w : List Bool) (i : Nat) :
    let t := arrival w+223*i
    run (anchored true w) t ((t:Int)+2-293*i)=(!(odd (w.count true) ^^ odd i)) := by
  dsimp only
  rw [shifted]
  have h := ((recurring w) i).raw.1
  rw [Ruler.frame] at h
  rw [←h]
  congr 1
  unfold origin
  omega

theorem translated (fire : Bool) (w : List Bool) (lag : Nat) (gap : Int) (t : Nat) :
    Change (anchored fire w) lag gap 0 t ↔ Change (install fire w) lag gap (origin w) t := by
  simp only [Change,Match,shifted,Int.zero_add]
  rw [show (0:Int)-gap+origin w=origin w-gap by omega,
    show 1+origin w=origin w+1 by omega,show 1-gap+origin w=origin w+1-gap by omega]

inductive Sensor where
  | pair
  | short
  deriving DecidableEq

def Sensor.lag : Sensor → Nat
  | .pair => 16994
  | .short => 58

def Sensor.gap : Sensor → Int
  | .pair => 0
  | .short => 58

def Sensor.rings (a : Sensor) (x : Row) (t : Nat) := Change x a.lag a.gap 0 t

theorem before (fire : Bool) (w : List Bool) (a : Sensor) (t : Nat)
    (l : fire=false ∨ t+a.lag≤arrival w) : ¬a.rings (anchored fire w) t := by
  unfold Sensor.rings
  rw [translated]
  apply (cells fire w).still _ (by unfold origin;omega)
    (by cases a <;> decide) (by cases a <;> decide)
  intro r g
  cases fire
  · exact locked w r
  exact (pressed w).prior _ (by simp at l;omega)

theorem late (w : List Bool) (a : Sensor) (r : Nat) :
    ∃t≥r,a.rings (anchored true w) t := by
  simp only [Sensor.rings,translated]
  cases a
  · exact (recurring w).verticalFires (origin w) r
  exact (recurring w).shortFires (origin w) r

theorem report (fire : Bool) (w : List Bool) (a : Sensor) :
    (∃t,a.rings (anchored fire w) t) ↔ fire=true := by
  cases fire
  · exact ⟨fun ⟨t,h⟩ => False.elim (before false w a t (.inl rfl) h),fun h => by cases h⟩
  obtain ⟨t,_,h⟩ := late w a 0
  exact ⟨fun _ => rfl,fun _ => ⟨t,h⟩⟩

theorem source (w : List Bool) (j : Int) :
    anchored true w j=(if j=8-origin w then false else anchored false w j) ∧
      anchored false w (8-origin w)=true := by
  unfold anchored
  simp only [show 8-origin w+origin w=8 by omega,show (j=8-origin w)=(j+origin w=8) by apply propext;omega]
  exact control w _

end Rule30.LampStop.Carrier29.Rim
