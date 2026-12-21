import Rule30.LampStopCarrier29RimOutput
import Rule30.LampStopCarrier29RimReturnIdle

/-! An unbounded input register forms the same physical low-digit contact as on the
stationary path. Its subsequent shift is open to arbitrary program continuation. -/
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

namespace Return
open Rearm (Machine West preload prep)

def wait := march 58 3886

def mount (s : RingScan.Tape) : RingScan.Tape :=
  Rec.concat Output.tail 5410 (preload wait s)

def plate := prep head 492 train
def transfer (s : RingScan.Tape) := mount (plate s)

variable {x : Row} {n k : Nat} {s : RingScan.Tape}

theorem front (h : Machine x n k (mount s)) :
    Edge x (n+5410) 58 (3886+58*(k/2)) (burst (odd k)) := by
  let y : Row := fun j =>
    if j≤ -↑(n+5410:Nat) then Output.tail (-j-↑n).toNat else x j
  have e : ∀i≥(1:Int)-↑(n+5410:Nat),y i=x i := fun i a => if_neg (by omega)
  have m : Machine y n k Output.tail := by
    refine ⟨h.space,Meter.same h.live (fun i a => e _ (by omega)),?_⟩
    funext i
    change y (-↑(n+i:Nat))=_
    by_cases u : i<5410
    · rw [e _ (by omega)]
      change West x n i=_
      rw [h.west,mount,Rec.concat,if_pos u]
    rw [show y (-↑(n+i:Nat))=Output.tail ((- -↑(n+i:Nat):Int)-↑n).toNat by
      unfold y; rw [if_pos (by omega)],show ((- -↑(n+i:Nat):Int)-↑n).toNat=i by omega]
  have a := Output.formed m
  refine ⟨a.aligned,?_,?_⟩
  · intro i l
    have g := a.prior i l
    rw [Quad.Pulse.Beat.Toggle.trit,Ruler.same e _ _ (by omega),Ruler.same e _ _ (by omega)] at g
    exact g
  intro i l
  have g := a.emit i l
  rw [Quad.Pulse.Beat.Toggle.trit,←Ruler.add] at g ⊢
  rw [Ruler.same e _ _ (by omega),Ruler.same e _ _ (by omega)] at g
  exact g

theorem loaded (h : Machine x n k (mount s)) :
    Shows (frame x 3886) (n+5410) (argument k) ∧ West (frame x 3886) (n+5410)=s := by
  have e := front h
  constructor
  · cases k with
    | zero => exact e.emit
    | succ k =>
      cases k with
      | zero => exact e.emit
      | succ k =>
        intro i l
        simp only [argument,march] at l ⊢
        simp only [List.length_map,List.length_range] at l
        rw [List.getElem_map,List.getElem_range,
          Quad.Pulse.Beat.Toggle.trit,←Ruler.add]
        exact (e.prior _ (by omega)).trans (mode_congr (by omega))
  have f : Shows x (n+5410) wait := by
    intro i l
    simp only [wait,march] at l ⊢
    simp only [List.length_map,List.length_range] at l
    rw [List.getElem_map,List.getElem_range]
    exact e.prior _ (by omega)
  have d : West x (n+5410)=preload wait s := by
    rw [show West x (n+5410)=drop (West x n) 5410 by
      funext i;simp [West,drop,Nat.add_assoc],h.west,mount,Rec.tail]
  have g := Rearm.release (by omega : 2≤n+5410) f d
  rw [show wait.length=3886 by simp [wait,march]] at g
  exact g

theorem gate (h : Machine x n k (transfer s)) :
    Pair.Signal (frame x 4261) (n+5902) 0 0 (some (decide (k≠1))) ∧
    West (frame x 4261) (n+5902)=s := by
  obtain ⟨a,e⟩ := loaded (s:=plate s) h
  obtain ⟨g,d⟩ := Rearm.section_run (by omega) a e (route k)
  rw [show train.length=375 by simp [train,Rearm.carrier],←Ruler.add] at g d
  exact ⟨⟨rfl,by omega,by rw [Ruler.origin];exact g⟩,d⟩

end Return
end Rule30.LampStop.Carrier29.Rim
