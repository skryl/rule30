import Rule30.GridRevisitVisitDispatchFlag

/-!
Packed exhaustive check over one 32,768-pulse period including all twelve possible subphases. Lane numbers differing by 128 share the low 31 cells.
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
set_option maxRecDepth 24000

def hits (r : Nat) := (((2^20480-1)/(2^5120-1)) <<< (40*r+16))
def expected (t : Nat) :=
  if t=202 then hits 4 else if t=94 then hits 37 else 0

def wire (t : Nat) := history.reverse[t%12]'(by rw [show history.reverse.length=12 by rfl];omega)
def plane : Nat → Nat
  | 0 => seeds
  | t+1 => drive (wire t) (plane t)

def scan : Nat → Bool
  | 0 => true
  | t+1 => (probe (plane t)==expected t) && scan t

theorem checked : scan 768=true := by decide +kernel

theorem probe_ok {t : Nat} (l : t<768) : probe (plane t)=expected t := by
  have f (m : Nat) (h : scan m=true) (p : t<m) : probe (plane t)=expected t := by
    induction m with
    | zero => omega
    | succ m ih =>
      rw [scan,Bool.and_eq_true,beq_iff_eq] at h
      by_cases e : t=m
      · exact e.symm ▸ h.1
      exact ih h.2 (by omega)
  exact f 768 checked l

theorem whichLane (t : Nat) (i : Fin 512) :
    (expected t).testBit (anchor i)=true ↔
      (t=202 ∧ i.val%128=4) ∨ (t=94 ∧ i.val%128=37) := by
  have w : ∀i : Fin 512, (hits 4).testBit (anchor i)=(i.val%128==4) ∧
      (hits 37).testBit (anchor i)=(i.val%128==37) := by decide +kernel
  unfold expected
  split
  · rename_i h
    rw [(w i).1,h]
    simp
  split
  · rename_i _ h
    rw [(w i).2,h]
    simp
  rename_i h g
  simp [h,g]

end Dispatch

end Rule30.Grid.Revisit.Visit
