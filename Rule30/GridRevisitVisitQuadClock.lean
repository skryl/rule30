import Rule30.GridRevisitVisitQuadSweep

/-!
Every one of the 128 consecutive lane transfers occurs on the same orbit. The only eastern assumption is the common 20-bit periodic half-line. Cells above ray 41 are unconstrained.
-/
namespace Rule30.Grid.Revisit.Visit
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field Saturate
open TwentyThree.ArrayBit.Parallel.Ripple (history)
open Arithmetic (Unitriangular Transform)
set_option maxHeartbeats 13000000
set_option maxRecDepth 8000
set_option Elab.async false

namespace Quad
open Three (East western)
open Ruler (frame)
def Low (x : Tape) (v : Nat) := ∀j<42,x j=v.testBit j

variable {x : Tape} {v w : Nat} {i : Fin 512}

theorem restore (p : block w i=v <<< 2) (h : Low x v) : Lane w i x := by
  intro j l
  rw [fromBlock p l]
  match j with
  | 0 | 1 => rfl
  | j+2 => rw [pad,Nat.add_sub_cancel,h j (by omega),decide_eq_true (by omega : j+2≥2)];rfl

theorem extract (p : block w i=v <<< 2) (h : Lane w i x) : Low x v := by
  intro j l
  have r := h (j+2) (by omega)
  rw [fromBlock p (by omega),Nat.add_sub_cancel,decide_eq_true (by omega : j+2≥2),
    Bool.true_and] at r
  exact r.symm

def spun (j : Nat) := (shifted.reverse.take j).reverse

theorem run12 {y : Row} (h : East y 0) :
    western (frame y 12)=fillTrace shifted (western y) := by
  have f : ∀t : Fin 12, spun (t.val+1)=Dispatch.wire (8+t.val)::spun t := by decide +kernel
  suffices z : ∀t≤12, western (frame y t)=fillTrace (spun t) (western y) from
    z 12 (by decide)
  intro t l
  induction t with
  | zero => rw [Ruler.origin];rfl
  | succ t ih =>
    rw [Three.western_next,(h.stays t).input,Nat.zero_add,ih (by omega),
      show spun (t+1)=_ from f ⟨t,by omega⟩]
    rfl

theorem east {y : Row} (h : East y 0) (t : Nat) : East (frame y (12*t)) 0 := by
  intro z l
  rw [h.stays _ _ l,Three.wind,Three.wind,Three.phaseBit,Three.phaseBit]
  rw [show (0+12*t)%12=0%12 by omega]

theorem march {y : Row} {p : Nat} (h : East y 0)
    (l : Lane (page p) i (western y)) (j : Nat) :
    Lane (batch p j) i (western (frame y (12*j))) := by
  induction j with
  | zero => rw [Ruler.origin];exact l
  | succ j ih =>
    rw [Nat.mul_succ,Ruler.add,run12 (east h j)]
    exact ih.all shifted

theorem clear {y : Row} (h : East y 0) {p : Fin 16} {q : Fin 4}
    (l : Low (western y) (entry p q)) :
    Low (western (frame y 98304)) (final p q) := by
  suffices a : ∀j≤128, Low (western (frame y (768*j))) (point p q j) from a 128 (by decide)
  intro j m
  induction j with
  | zero => rw [Ruler.origin,start];exact l
  | succ j ih =>
    have b := links p q ⟨j,by omega⟩
    have e : East (frame y (768*j)) 0 := by
      rw [show 768*j=12*(64*j) by omega]
      exact east h (64*j)
    have w := march e (restore b.1 (ih (by omega))) 64
    rw [sweep] at w
    rw [Nat.mul_succ,Ruler.add]
    exact extract b.2 w

end Quad

end Rule30.Grid.Revisit.Visit
