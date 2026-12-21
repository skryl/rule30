import Rule30.LampStopCarrier29RimBack

/-! Inverting 85 ticks loses at most three whole 293-site plates. The next plate
then has exactly the original phase, so this bound repeats at any depth. -/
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

namespace Back

/-- Ends of successive 010 blocks. The offset 866 at the last step is rounded
up to 879 to align the next group of 85 steps. -/
def points (i : Nat) :=
  (([0, 4, 13, 30, 36, 58, 70, 77, 81, 93, 99, 103, 118, 133, 136, 152, 155, 175,
    186, 189, 200, 207, 214, 225, 235, 240, 243, 257, 285, 289, 292, 296, 299, 303,
    310, 323, 354, 362, 376, 404, 407, 410, 418, 421, 442, 446, 454, 457, 461, 464,
    469, 474, 477, 493, 500, 505, 509, 534, 541, 558, 567, 578, 592, 599, 607,
    611, 629, 640, 654, 666, 671, 683, 708, 712, 741, 770, 786, 794, 799, 808,
    812, 834, 845, 854, 860, 866] : List Nat)[i]?).getD 0

def start (i : Nat) := points (i+1)-3
def undo (i : Nat) := (58-i%58)%58
def loss (k : Nat) := 879*(k/85)+points (k%85)
def guard (k : Nat) := 3*((k+84)/85)

private theorem check : ∀i : Fin 85,
    let a := start i.val
    let p := undo i.val
    points i.val≤a ∧ a+3=points (i.val+1) ∧ points (i.val+1)≤879 ∧
      field p a=false ∧ field p (a+1)=true ∧ field p (a+2)=false := by decide +kernel

variable {x : Row} {n k p : Nat}

theorem nextField (k i : Nat) :
    field (undo k) (879*(k/85)+i)=field (undo (k%85)) i := by
  rw [field,field,
    show (879*(k/85)+i)%293=i%293 by omega,
    show (879*(k/85)+i)/293=3*(k/85)+i/293 by omega,
    Plate.word,Plate.word]
  have e : (undo k+9*(3*(k/85)+i/293))%58=(undo (k%85)+9*(i/293))%58 := by
    unfold undo
    omega
  rw [e]

theorem backwards (a : Clean (frame x 1) n (undo k) (loss k)) :
    Clean x n (undo (k+1)) (loss (k+1)) := by
  have h := check ⟨k%85,by omega⟩
  dsimp only at h
  let q := 879*(k/85)+start (k%85)
  have f : Clean x n (undo (k+1)) (q+3) := by
    apply restore a (by unfold q loss;omega) _ (by unfold undo;omega)
    unfold q
    rw [Nat.add_assoc,Nat.add_assoc,nextField,nextField,nextField]
    exact h.2.2.2
  intro i l
  apply f
  unfold loss at l
  unfold q
  by_cases u : k%85=84
  · have e : (k+1)%85=0 := by omega
    rw [e,show points 0=0 by rfl] at l
    omega
  rw [show (k+1)%85=k%85+1 by omega] at l
  omega

theorem rewind (h : Stock (frame x k) n 0) : Clean x n (undo k) (loss k) := by
  induction k generalizing x with
  | zero =>
    rw [Ruler.origin] at h
    exact clean h
  | succ k ih =>
    rw [Nat.add_comm,Ruler.add] at h
    exact backwards (ih h)

theorem bound (k : Nat) : loss k≤293*guard k := by
  unfold loss guard
  by_cases l : k%85=0
  · rw [l,show points 0=0 by rfl]
    omega
  have u : points (k%85)≤879 := by
    have q := (check ⟨k%85-1,by omega⟩).2.2.1
    dsimp only at q
    rw [show k%85-1+1=k%85 by omega] at q
    exact q
  omega

theorem shield (h : Stock (frame x k) n 0) {m : Nat} (l : guard k≤m) :
    Stock x (n+293*m) (undo k+9*m) := by
  have b := bound k
  intro j i r
  change i<293 at r
  rw [show n+293*m+293*j+i=n+(293*m+293*j+i) by omega,
    rewind h _ (by omega),field,show (293*m+293*j+i)%293=i by omega,
    show (293*m+293*j+i)/293=m+j by omega,
    show undo k+9*(m+j)=undo k+9*m+9*j by omega]

end Back
end Rule30.LampStop.Carrier29.Rim
