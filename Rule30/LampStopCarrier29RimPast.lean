import Rule30.LampStopCarrier29RimGuard

/-! A receiver attached at an arbitrary prior time. The observer is translated farther
west by a distance depending only on that prior time, without knowledge of payload or count. -/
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

variable {x : Row} {n T t p m : Nat} {b : Bool}

theorem history (s : Stock (frame x T) n 0) (l : guard T<m) :
    ∀r<T,trit x (n+293*m) r=mode (undo T+9*m+r) := by
  intro r q
  have a : Stock (frame (frame x r) (T-r)) n 0 := by
    rw [←Ruler.add,show r+(T-r)=T by omega]
    exact s
  have e := (shield a (m:=m-1) (by unfold guard at l ⊢;omega)).first.out
  rw [Quad.Pulse.Beat.Toggle.trit,Ruler.origin,
      show n+293*(m-1)+Plate.cell.span=n+293*m by rw [show Plate.cell.span=293 by rfl];omega] at e
  exact e.trans (mode_congr (by rw [show Plate.cell.shift=9 by rfl];unfold undo;omega))

theorem extend (s : Stock (frame x T) n 0) (l : guard T<m)
    (h : ArrivalAt (frame x T) (n+293*m) (0+9*m) t b) :
    ArrivalAt x (n+293*m) (undo T+9*m) (T+t) b := by
  have f := h.aligned
  refine ⟨by unfold undo;omega,?_,?_⟩
  · intro i r
    by_cases q : i<T
    · exact history s l _ q
    obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le (by omega : T≤i)
    rw [Quad.Pulse.Beat.Toggle.trit,Ruler.add]
    exact (h.prior a (by omega)).trans (mode_congr (by unfold undo;omega))
  rw [Quad.Pulse.Beat.Toggle.trit,Ruler.add]
  exact h.observed

theorem receive (s : Stock (frame x T) n 0) (l : guard T<m)
    (g : Wave (frame x T) n 0 t b) :
    Stock x (n+293*m) (undo T+9*m) ∧
    Wave x (n+293*m) (undo T+9*m) (T+t+223*m) (b ^^ odd m) := by
  refine ⟨shield s (by omega),?_⟩
  intro j
  have u : ((b ^^ odd m) ^^ odd j)=(b ^^ odd (m+j)) := by
    have e : odd (m+j)=(odd m ^^ odd j) := by
      by_cases a : m%2=1 <;> by_cases c : j%2=1
      · simp [odd,a,c,show (m+j)%2=0 by omega]
      · simp [odd,a,c,show (m+j)%2=1 by omega]
      · simp [odd,a,c,show (m+j)%2=1 by omega]
      simp [odd,a,c,show (m+j)%2=0 by omega]
    rw [e,Bool.xor_assoc]
  rw [u,show n+293*m+293*j=n+293*(m+j) by omega,
    show undo T+9*m+9*j=undo T+9*(m+j) by omega,
    show T+t+223*m+223*j=T+(t+223*(m+j)) by omega]
  exact extend s (by omega) (g _)

end Back
end Rule30.LampStop.Carrier29.Rim
