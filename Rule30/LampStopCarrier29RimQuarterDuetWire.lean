import Rule30.LampStopCarrier29RimQuarterDuetFace

/-! Only the chosen observation round, static switch and program timing enter the western preparation. The remaining delay and outgoing command may be unknown. -/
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

namespace Adjust.Quarter.Duet

namespace Sensor
open Rearm (West preload)

def seed (q : Bool) (r : Nat) := rounds (state q) r

def route (q : Bool) (r : Nat) :=
  send (word 136 (seed q r)) (periods r) ++ common q

def running (d : Bool) (k r : Nat) := decide (4*r<lag d k)

def active (q d : Bool) (k r : Nat) :=
  answer q (lowBit d k) (running d k r)

def install (q d : Bool) (r : Nat) (s : RingScan.Tape) :=
  preload (Threshold.wait d)
    (Rearm.prep (word 136 (seed q r)) 11 (route q r) s)

variable {x : Row} {n k r : Nat} {q d : Bool} {s : RingScan.Tape}

theorem returnSeed (q : Bool) (r : Nat) : rounds (seed q r) r=state q := by
  unfold seed rounds
  split <;> simp [involution]

theorem length (q : Bool) (r : Nat) : (route q r).length=464*r+8 := by
  rw [route,List.length_append,length_send,show (common q).length=8 by cases q <;> decide]
  simp [periods]

theorem train (a : Report x n d k) (l : 4*r≤lag d k) :
    Shows (frame x (base d)) n (periods r) := by
  intro i z
  have v : i<464*r := by simpa [periods] using z
  simp only [periods,List.getElem_map,List.getElem_range]
  rw [Quad.Pulse.Beat.Toggle.trit,←Ruler.add]
  exact (a.silent _ (by unfold departure;omega)).trans
    (beat_congr (by unfold shift base;cases d <;> simp <;> omega))

theorem test (a : Report x n d k) (l : 4*r≤lag d k) :
    Shows (frame x (date d r)) n (gate (odd k) (lowBit d k) (running d k r)) := by
  by_cases h : 4*r<lag d k
  · rw [running,decide_eq_true h,gate,if_pos rfl]
    intro i z
    have v : i<116 := by simpa [Threshold.untouched] using z
    simp only [Threshold.untouched,List.getElem_map,List.getElem_range]
    rw [Quad.Pulse.Beat.Toggle.trit,←Ruler.add]
    exact (a.silent _ (by unfold date departure;omega)).trans
      (beat_congr (by unfold date shift base;cases d <;> simp <;> omega))
  rw [running,decide_eq_false h,show date d r=departure d k by unfold date departure;omega]
  exact a.fresh

theorem stream (a : Report x n d k) (l : 4*r≤lag d k)
    (u : Accept q (running d k r))
    (h : At (frame x (base d)) n 136 (seed q r)) :
    Shows (frame x (base d)) (n+11) (route q r) ∧
    frame x (date d r+8) (-↑(n+10:Nat))=(!active q d k r) := by
  have w := progress a h l
  rw [returnSeed] at w
  obtain ⟨g,f⟩ := reads u w (test a l)
  rw [Ruler.add]
  refine ⟨concat (traffic h (train a l)) ?_,f⟩
  rw [length_send,show (periods r).length=464*r by simp [periods],←Ruler.add]
  exact g

theorem prepared (a : Report x n d k) (m : 2≤n)
    (y : West x n=install q d r s) :
    At (frame x (base d)) n 136 (seed q r) ∧
    West (frame x (base d)) (n+11)=preload (route q r) s := by
  have p : Shows x n (Threshold.wait d) := by
    intro i g
    have u : i<base d := by simpa [Threshold.wait] using g
    simp only [Threshold.wait,List.getElem_map,List.getElem_range]
    exact a.silent i (by unfold departure;omega)
  unfold install at y
  have f := Rearm.release m p y
  rw [show (Threshold.wait d).length=base d by simp [Threshold.wait]] at f
  refine ⟨?_,Rearm.farther f⟩
  intro i g
  change West (frame x (base d)) n i=_
  rw [f,Rearm.prep,Rec.concat,if_pos g]

theorem relay (a : Report x n d k) (m : 2≤n) (y : West x n=install q d r s)
    (l : 4*r≤lag d k) (u : Accept q (running d k r)) :
    West (frame x (date d r+8)) (n+11)=s ∧
    frame x (date d r+8) (-↑(n+10:Nat))=(!active q d k r) := by
  obtain ⟨h,z⟩ := prepared a m y
  obtain ⟨g,f⟩ := stream a l u h
  have w := Rearm.release (by omega) g z
  rw [length,←Ruler.add,←Nat.add_assoc] at w
  exact ⟨w,f⟩

end Sensor

end Adjust.Quarter.Duet
end Rule30.LampStop.Carrier29.Rim
