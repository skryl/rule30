import Rule30.LampStopCarrier29MeterWrite

/-! A four-cell packet runs west through a blank interval and computes on an independent pair at its far end. -/
namespace Rule30.LampStop.Carrier29.Meter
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

namespace Packet

variable {x : Row} {n j k : Nat} {a q b : Bool}

def Line (x : Row) (n j : Nat) (a q b : Bool) : Prop :=
  strip x n 0=a ∧ strip x n 1=false ∧ strip x n 2=true ∧ strip x n 3=true ∧
  (∀ z,4≤z → z<j → strip x n z=false) ∧ strip x n j=q ∧ strip x n (j+1)=b

theorem tick (x : Row) (n z : Nat) :
    strip (frame x 1) n (z+2)=
      (strip x n (z+2) ^^ (strip x n (z+1) || strip x n z)) := by
  unfold strip
  rw [Three.drift x 0,Ruler.origin]
  congr 3 <;> omega

theorem skip (x : Row) (n z : Nat) :
    strip x (n+2) z=strip x n (z+2) := by
  unfold strip
  congr 1
  omega

theorem Line.shift (h : Line x n (j+2) a q b) (l : 4≤j) :
    Line (frame x 1) (n+2) j (!a) q (b ^^ q) := by
  obtain ⟨r,s,t,u,v,w,c⟩ := h
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · rw [skip,tick,r,s,t]
    simp
  · rw [skip,tick,s,t,u];rfl
  · rw [skip,tick,t,u,v _ (by decide) (by omega)];rfl
  · rw [skip,tick,u,v _ (by decide) (by omega),v _ (by decide) (by omega)];rfl
  · intro z m e
    rw [skip,tick,v _ (by omega) (by omega),v _ (by omega) (by omega),
      v _ (by omega) (by omega)]
    rfl
  · rw [skip,tick,w,v _ (by omega) (by omega),v _ (by omega) (by omega)]
    simp
  · rw [skip,tick,show j+1+2=j+2+1 by omega,c,show j+1+1=j+2 by omega,w,
      v _ (by omega) (by omega)]
    simp

theorem Line.hit (h : Line x n 5 a q b) :
    strip (frame x 3) n 6=(b ^^ true ^^ (a && !q)) := by
  obtain ⟨r,s,t,u,v,w,c⟩ := h
  have d := v 4 (by decide) (by decide)
  rw [show 3=1+1+1 by decide,Ruler.add _ (1+1) 1,Ruler.add x 1 1,
    tick _ _ 4,tick (frame x 1) _ 4,tick (frame x 1) _ 3,tick (frame x 1) _ 2,
    tick _ _ 4,tick _ _ 3,tick _ _ 2,tick _ _ 1,tick _ _ 0,
    r,s,t,u,d,w,c]
  cases a <;> cases q <;> cases b <;> rfl

theorem Line.toggle (h : Line x n 4 a q b) :
    strip (frame x 2) n 4=(q ^^ a) := by
  obtain ⟨r,s,t,u,_,w,_⟩ := h
  rw [Ruler.add x 1 1,tick _ _ 2,tick _ _ 2,tick _ _ 1,tick _ _ 0,r,s,t,u,w]
  cases a <;> cases q <;> rfl

theorem Line.write (h : Line x n (5+2*k) a q b) :
    strip (frame x (k+3)) n (6+2*k)=(b ^^ decide (k%2=0) ^^ (a && !q)) := by
  induction k generalizing n x a b with
  | zero => exact h.hit
  | succ k ih =>
    rw [show 5+2*(k+1)=5+2*k+2 by omega] at h
    have f := ih (h.shift (by omega))
    rw [skip,←Ruler.add] at f
    rw [show k+1+3=1+(k+3) by omega,show 6+2*(k+1)=6+2*k+2 by omega,f]
    have e : decide ((k+1)%2=0)=(!decide (k%2=0)) := by
      by_cases l : k%2=0
      · simp [l,show (k+1)%2≠0 by omega]
      simp [l,show (k+1)%2=0 by omega]
    rw [e]
    cases a <;> cases q <;> cases b <;> cases decide (k%2=0) <;> rfl

theorem Line.select (h : Line x n (4+2*k) a q b) :
    strip (frame x (k+2)) n (4+2*k)=(q ^^ decide (k%2=1) ^^ a) := by
  induction k generalizing n x a b with
  | zero => simp only [Nat.mul_zero,Nat.add_zero,h.toggle];simp
  | succ k ih =>
    rw [show 4+2*(k+1)=4+2*k+2 by omega] at h
    have f := ih (h.shift (by omega))
    rw [skip,←Ruler.add] at f
    rw [show k+1+2=1+(k+2) by omega,show 4+2*(k+1)=4+2*k+2 by omega,f]
    have e : decide ((k+1)%2=1)=(!decide (k%2=1)) := by
      by_cases l : k%2=1
      · simp [l,show (k+1)%2≠1 by omega]
      simp [l,show (k+1)%2=1 by omega]
    rw [e]
    cases a <;> cases q <;> cases decide (k%2=1) <;> rfl

end Packet
end Rule30.LampStop.Carrier29.Meter
