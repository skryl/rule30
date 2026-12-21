import Rule30.LampStopCarrier29RimQuarterThreshold

/-! Both choices have a fixed startup interval independent of every count.
At its end the new low bit, either incoming marker, or the uninterrupted
clock itself drives the next count assignment. -/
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

namespace Adjust.Quarter.Threshold
open Rearm (Machine West preload prep)
variable {x : Row} {n k : Nat} {d : Bool} {s : RingScan.Tape}

def wait (d : Bool) := (List.range (base d)).map fun r => beat (shift d+r)
def receiver (s : RingScan.Tape) := prep head 328 train s
def installation (d : Bool) (s : RingScan.Tape) := preload (wait d) (receiver s)

theorem loaded (l : 2≤n) (h : Report x n d k) (e : West x n=installation d s) :
    Shows (frame x (base d)) n (source d k) ∧
    West (frame x (base d)) n=receiver s := by
  constructor
  · by_cases z : lag d k=0
    · rw [source,if_pos z]
      have a := h.fresh
      rw [departure,z,Nat.mul_zero,Nat.add_zero] at a
      exact a
    rw [source,if_neg z]
    intro i r
    have g : i<116 := by simpa [untouched] using r
    simp only [untouched,List.getElem_map,List.getElem_range]
    rw [Quad.Pulse.Beat.Toggle.trit,←Ruler.add]
    have u := h.silent (base d+i) (by unfold departure;omega)
    exact u.trans (beat_congr (by unfold shift base;cases d <;> simp <;> omega))
  have p : Shows x n (wait d) := by
    intro i r
    have u : i<base d := by simpa [wait] using r
    simp only [wait,List.getElem_map,List.getElem_range]
    exact h.silent i (by unfold departure;omega)
  have j := Rearm.release (s:=receiver s) l p e
  rw [show (wait d).length=base d by simp [wait]] at j
  exact j

theorem receive (l : 2≤n) (h : Report x n d k) (e : West x n=installation d s) :
    Pair.Signal (frame x (base d+248)) (n+328) 0 0 (some (test d k)) ∧
    West (frame x (base d+248)) (n+328)=s := by
  obtain ⟨a,g⟩ := loaded l h e
  obtain ⟨u,v⟩ := Rearm.section_run (s:=s) l a g (route d k)
  rw [show train.length=248 by simp [train,Rearm.carrier],←Ruler.add] at u v
  exact ⟨⟨rfl,by omega,by rw [Ruler.origin];exact u⟩,v⟩

end Adjust.Quarter.Threshold
end Rule30.LampStop.Carrier29.Rim
