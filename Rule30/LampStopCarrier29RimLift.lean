import Rule30.LampStopCarrier29RimPad0
import Rule30.LampStopCarrier29RimPad1
import Rule30.LampStopCarrier29RimPad2
import Rule30.LampStopCarrier29RimPad3
import Rule30.LampStopCarrier29RimPad4

/-! Five passive zero fields leave the counter untouched and make a longer outgoing word available. -/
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

variable {x : Row} {n i r : Nat}

theorem pad (l : i<5) :
    ∃cs,Field.Pair.Prime.parts (stage i) (runUp i) cs 715 (start false)=true := by
  have : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl
  · exact ⟨_,ok0⟩
  · exact ⟨_,ok1⟩
  · exact ⟨_,ok2⟩
  · exact ⟨_,ok3⟩
  exact ⟨_,ok4⟩

theorem bridge (l : 2≤n) (a : Shows x n (stage i)) (s : Carrier29.Slot x n false 0)
    (u : i<5) : Shows x (n+715) (runUp i) := by
  let r := 12+2*(stage i).length+2*(runUp i).length
  have f := Lane.view x r
  have h := (f.history l (u:=stage i) (by unfold r;omega)).mpr a
  obtain ⟨cs,c⟩ := pad u
  have b := Field.Pair.Prime.parts_ok (n:=r+n) (by omega) ⟨h⟩ (by
    intro j hj
    rw [f _ (by omega),show (↑r-↑(r+n+j:Nat):Int)= -↑(n+j:Nat) by omega,s _ hj]
    rfl) c
  rw [Nat.add_assoc] at b
  exact (f.history (by omega) (by unfold r;omega)).mp b.future

theorem unwind (a : Shows x n (runUp i)) :
    (∀j<488,trit x n j=clock (5+j)) ∧ Shows (frame x 488) n (stage (i+1)) := by
  unfold runUp at a
  constructor
  · intro j l
    have h := a j (by simp;omega)
    rw [List.getElem_append_left (by simp;omega),List.getElem_map,List.getElem_range] at h
    exact h
  intro j l
  have h := a (488+j) (by simp;omega)
  rw [List.getElem_append_right (by simp),Quad.Pulse.Beat.Toggle.trit,Ruler.add] at h
  simp only [List.length_map,List.length_range,Nat.add_sub_cancel_left] at h
  exact h

theorem amplify (l : 2≤n) (a : Shows x n (stage i)) (s : Packed x n 0 (List.replicate r false))
    (u : i+r≤5) : Shows (frame x (488*r)) (n+715*r) (stage (i+r)) := by
  induction r generalizing i x n with
  | zero => simpa [Ruler.origin]
  | succ r ih =>
    rw [List.replicate_succ] at s
    obtain ⟨q,d⟩ := s
    obtain ⟨h,g⟩ := unwind (bridge l a q (by omega))
    have z := ih (by omega) g (period (quiet d h) (u:=0) (by decide)) (by omega)
    rw [show 488*(r+1)=488+488*r by omega,show n+715*(r+1)=n+715+715*r by omega,
        show i+(r+1)=i+1+r by omega,Ruler.add]
    exact z

def padded (w : List Bool) := w ++ List.replicate 5 false

theorem size (w : List Bool) : (padded w).length=w.length+5 := by simp [padded]
theorem exactCount (w : List Bool) : (padded w).count true=w.count true := by simp [padded]

theorem boosted (w : List Bool) :
    Shows (frame (board true (padded w)) (date (padded w))) (port (padded w)) (stage 5) := by
  obtain ⟨h,d⟩ := visit w (List.replicate 5 false)
  have z := amplify (i:=0) (by unfold port;omega) h.active d (by decide)
  rw [show date (padded w)=date w+488*5 by unfold date cost;rw [size,exactCount];omega,
    show port (padded w)=port w+715*5 by unfold port;rw [size];omega,
    Ruler.add]
  exact z

end Rule30.LampStop.Carrier29.Rim
