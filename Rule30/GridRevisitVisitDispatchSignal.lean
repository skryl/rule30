import Rule30.GridRevisitVisitDispatchFlagCheck

/-!
Exact all-time recognition on the recurring moving boundary. Every occurrence of the raw 17-cell word is one of the two intended launcher phases.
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

namespace Dispatch

set_option exponentiation.threshold 24576

variable {w v m t r a : Nat} {i : Fin 512} {x : Tape}

private theorem cleanPart (k : Nat) (h : (smear v k).testBit m=false) (l : r<2^k) :
    v.testBit (m+r)=false := by
  induction k generalizing m r with
  | zero =>
    rw [show r=0 by omega]
    exact h
  | succ k ih =>
    rw [smear,Nat.testBit_or,Nat.testBit_shiftRight,Bool.or_eq_false_iff] at h
    by_cases e : r<2^k
    · exact ih h.1 e
    rw [Nat.pow_succ] at l
    rw [show m+r=2^k+m+(r-2^k) by omega]
    exact ih h.2 (by omega)

theorem Lane.recognizes (h : Lane w i x) (g : (probe w).testBit (anchor i)=true) :
    Flag x := by
  have z : ∀i : Fin 512, block key i=((Socket.code .direct <<< 14) <<< 2) ∧
      starts.testBit (anchor i)=true := by decide +kernel
  obtain ⟨q,u⟩ := z i
  rw [probe,Nat.testBit_xor,Nat.testBit_and,u,Bool.true_and,Bool.true_xor,
    Bool.not_eq_true',mismatch,Nat.testBit_or,Nat.testBit_shiftRight,
    Bool.or_eq_false_iff] at g
  intro r l
  have f : (w ^^^ key).testBit (anchor i+r)=false := by
    by_cases b : r<16
    · exact cleanPart 4 g.1 b
    rw [show r=16 by omega,Nat.add_comm]
    exact g.2
  rw [anchor,Nat.add_assoc,Nat.testBit_xor,h _ (by omega),fromBlock q (by omega),
    show 16+r=(14+r)+2 by omega,pad,Nat.add_sub_cancel,decide_eq_true (by omega : 14+r+2≥2),
    Nat.testBit_shiftLeft,decide_eq_true (by omega : 14+r≥14),show 14+r-14=r by omega] at f
  cases h1 : x (14+r) <;> cases h2 : (Socket.code Socket.Mode.direct).testBit r <;>
    simp [h1,h2] at f ⊢

private theorem localPlane (k r : Nat) (u : r≤12) :
    plane (12*k+r)=driveMany (idle r) (plane (12*k)) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    have e : ∀j : Fin 12,idle (j.val+1)=wire j :: idle j := by decide +kernel
    rw [←Nat.add_assoc,plane,ih (by omega),e ⟨r,by omega⟩,driveMany]
    have m : wire (12*k+r)=wire r := by
      unfold wire
      congr 1
      omega
    rw [m]

private theorem batchEq (k : Nat) : plane (12*k)=batch k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.mul_succ,localPlane k 12 (by decide),ih,show idle 12=history from rfl]
    rfl

theorem laneAt (a t : Nat) :
    Lane (plane (12*((a+t/12)%64)+t%12)) (index ((a+t/12)/64)) (strip a t) := by
  let j := a+t/12
  have h := (grid (j/64)).sweep (j%64)
  rw [add,show 64*(j/64)+j%64=j by omega] at h
  rw [localPlane _ _ (by omega),batchEq,instant]
  exact h.all _

theorem recognized (a t : Nat) :
    signal (stock a) t ↔ t%12=10 ∧ ((a+t/12)%8192=272 ∨ (a+t/12)%8192=2375) := by
  have e := laneAt a t
  have g : signal (stock a) t ↔
      (probe (plane (12*((a+t/12)%64)+t%12))).testBit (anchor (index ((a+t/12)/64)))=true :=
    ⟨fun h => e.found h,fun h => e.recognizes h⟩
  rw [g,probe_ok (by omega),whichLane]
  unfold index
  simp only
  omega

end Dispatch

end Rule30.Grid.Revisit.Visit
