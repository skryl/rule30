import Rule30.GridRevisitVisitDispatchIdle

/-!
Detect the literal seventeen-cell launcher, regardless of the argument. A packed negative certificate tests all alignments across one low-ray orbit.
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

def Flag (x : Tape) := ∀r<17,x (14+r)=(Socket.code .direct).testBit r
def signal (y : Row) (t : Nat) := Flag (fun r => run y t (↑t-↑r))

def key := spread (Socket.code .direct <<< 14)
def starts := spread (2^14)
def anchor (i : Fin 512) := 40*i.val+16
def smear (x : Nat) : Nat → Nat
  | 0 => x
  | k+1 =>
    let u := smear x k
    u ||| (u >>> (2^k))

def mismatch (w : Nat) :=
  let u := w ^^^ key
  (smear u 4) ||| (u >>> 16)

def probe (w : Nat) := starts ^^^ (starts &&& mismatch w)

variable {w v m : Nat} {i : Fin 512} {x : Tape}

private theorem maskKey : ∀i : Fin 512,
    block key i=((Socket.code .direct <<< 14) <<< 2) ∧
    starts.testBit (anchor i)=true := by
  decide +kernel

private theorem clean (k : Nat) (h : ∀r<2^k,v.testBit (m+r)=false) :
    (smear v k).testBit m=false := by
  induction k generalizing m with
  | zero => exact h 0 (by decide)
  | succ k ih =>
    rw [smear,Nat.testBit_or,Nat.testBit_shiftRight]
    rw [Nat.pow_succ] at h
    rw [ih (fun j l => h _ (by omega)),ih (m:=2^k+m)]
    · rfl
    intro j l
    rw [show 2^k+m+j=m+(2^k+j) by omega]
    exact h _ (by omega)

theorem Lane.found (h : Lane w i x) (p : Flag x) : (probe w).testBit (anchor i)=true := by
  obtain ⟨a,b⟩ := maskKey i
  have l (r : Nat) (u : r<17) : (w ^^^ key).testBit (anchor i+r)=false := by
    rw [anchor,Nat.add_assoc,Nat.testBit_xor,h _ (by omega),fromBlock a (by omega),
      show 16+r=(14+r)+2 by omega,pad,p r u,Nat.add_sub_cancel,
      decide_eq_true (by omega : 14+r+2≥2),Nat.testBit_shiftLeft,
      decide_eq_true (by omega : 14+r≥14),show 14+r-14=r by omega]
    simp
  have c : (mismatch w).testBit (anchor i)=false := by
    rw [mismatch,Nat.testBit_or,Nat.testBit_shiftRight,Nat.add_comm 16,
      clean 4 (fun r u => l _ (by change r<16 at u;omega)),l 16 (by decide)]
    rfl
  rw [probe,Nat.testBit_xor,Nat.testBit_and,b,c]
  rfl

end Dispatch

end Rule30.Grid.Revisit.Visit
