import Rule30.GridRevisitPhaseForkWakeShield

/-!
Only the final 31 ticks of prehistory straddle the lower seam.
Recover a 36-cell window there by left permutivity. The first
of these ticks is ruled out by the seam itself. The remaining
ticks and the 17-tick switch exclude the marker using only cells
known independently of the program and the eastern continuation.
-/
namespace Rule30.Grid.Revisit.PhaseCounter.Fork.Wake.Shield
open HiddenFollow.Phase HiddenTile
open Ruler (frame)
open LampStop.Borrow.Toggle (Probe.marker)
open LampStop.Borrow.Toggle
set_option Elab.async false
set_option maxHeartbeats 3500000
set_option maxRecDepth 7000
set_option exponentiation.threshold 4096

open LampStop.Octave.Half.Band (Layer Idle)
open Subtract.Delay.Hold.Epoch
open Subtract.Delay.Hold.Dense (mark)
variable {x y : Row} {j i : Int} {p t u n m k s : Nat} {c : Bool}

variable {d b : Bool}

theorem pull {w v : Nat} (h : Strip (frame x s) (j+36) 2 w)
    (u : Strip (frame x (s+1)) j 36 (tick (2^36*w+v))) (l : v<2^36) :
    Strip (frame x s) j 36 v := by
  let a := 2^36*w+v
  have recov (r i : Nat) (hi : i<38) (b : 36≤i+r) :
      frame x s (j+↑i)=a.testBit i := by
    induction r generalizing i with
    | zero =>
      have z := h (i-36) (by omega)
      rw [show j+36+↑(i-36:Nat)=j+↑i by omega] at z
      rw [show a=2^36*w+v from rfl,Nat.testBit_two_pow_mul_add _ l,if_neg (by omega)]
      exact z
    | succ r ih =>
      by_cases f : 36≤i
      · have z := h (i-36) (by omega)
        rw [show j+36+↑(i-36:Nat)=j+↑i by omega] at z
        rw [show a=2^36*w+v from rfl,Nat.testBit_two_pow_mul_add _ l,if_neg (by omega)]
        exact z
      have z : frame x (s+1) (j+↑i)=(tick a).testBit i := u i (by omega)
      rw [HiddenTile.advance,tick_bit,show j+↑i+1=j+↑(i+1) by omega,
        show j+↑i+2=j+↑(i+2) by omega,ih (i+1) (by omega) (by omega),
        ih (i+2) (by omega) (by omega),localRule,localRule] at z
      generalize (a.testBit (i+1) || a.testBit (i+2))=o at z
      cases o <;> simpa using z
  intro f a'
  rw [recov 36 f (by omega) (by omega)]
  rw [show a=2^36*w+v from rfl,Nat.testBit_two_pow_mul_add _ l,if_pos a']

def nearWord (d : Bool) := Layer (fun i => Table.clock (62+i)) 36
  (if d then 0x5d164e11 else 0x5d16b58d)

set_option maxHeartbeats 14000000 in
theorem recheck : ∀d, nearWord d 31=Switch.seed d ∧
    ∀r : Fin 31,nearWord d r.val<2^36 ∧
      (∀q : Fin 4,eff q.val=Table.clock (62+r.val) →
        tick (2^36*q.val+nearWord d r.val)%2^36=nearWord d (r.val+1)) ∧
      (0<r.val → ¬∀i : Fin 28,i.val≤r.val →
        (nearWord d r.val).testBit (35-r.val+i.val)=Probe.marker.testBit i.val) := by
  decide +kernel

set_option maxHeartbeats 28000000 in
theorem nearGate : ∀d b c,∀r : Fin 17,
    ¬∀i : Fin 28,r.val≤4+i.val →
      (Switch.layer d b c r.val).testBit (4+i.val-r.val)=Probe.marker.testBit i.val := by
  decide +kernel

end Rule30.Grid.Revisit.PhaseCounter.Fork.Wake.Shield
