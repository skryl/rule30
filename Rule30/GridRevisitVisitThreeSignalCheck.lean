import Rule30.GridRevisitVisitThreeLoop

/-!
At every ordinary tick of the register, test a 20-cell window that excludes all three data bits. The packed equality scan has one matching lane phase per instruction period.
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

namespace Three
open Dispatch

set_option exponentiation.threshold 24576
set_option maxRecDepth 24000

def mark : Nat := 0xd6392
def Flag (x : Tape) := ∀r<20,x (13+r)=mark.testBit r
def key := spread (mark <<< 13)
def positions := spread (2^13)
def pos (i : Fin 512) := 40*i.val+15
def probe (w : Nat) :=
  let u := w ^^^ key
  let invalid := smear (u ||| (u >>> 4)) 4
  positions ^^^ (positions &&& invalid)

variable {w v m r : Nat} {i : Fin 512} {x : Tape}

private theorem clear (k : Nat) (h : ∀j<2^k,v.testBit (m+j)=false) :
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

theorem found (h : Lane w i x) (p : Flag x) : (probe w).testBit (pos i)=true := by
  have z : ∀i : Fin 512,Dispatch.block key i=((mark <<< 13) <<< 2) ∧
      positions.testBit (pos i)=true := by decide +kernel
  obtain ⟨a,b⟩ := z i
  have l (j : Nat) (u : j<20) : (w ^^^ key).testBit (pos i+j)=false := by
    rw [pos,Nat.add_assoc,Nat.testBit_xor,h _ (by omega),fromBlock a (by omega),
      show 15+j=(13+j)+2 by omega,Dispatch.pad,p j u,Nat.add_sub_cancel,
      decide_eq_true (by omega : 13+j+2≥2),Nat.testBit_shiftLeft,
      decide_eq_true (by omega : 13+j≥13),show 13+j-13=j by omega]
    simp
  have c : (smear ((w ^^^ key) ||| ((w ^^^ key) >>> 4)) 4).testBit (pos i)=false := by
    apply clear 4
    intro j u
    change j<16 at u
    rw [Nat.testBit_or,Nat.testBit_shiftRight,show 4+(pos i+j)=pos i+(4+j) by omega,
      l _ (by omega),l _ (by omega)]
    rfl
  dsimp only [probe]
  rw [Nat.testBit_xor,Nat.testBit_and,b,c]
  rfl

def expected (t : Nat) := if t=368 then hits 122 >>> 1 else 0
def scan : Nat → Bool
  | 0 => true
  | t+1 => (probe (plane t)==expected t) && scan t

theorem checked : scan 768=true := by decide +kernel

theorem verify {t : Nat} (l : t<768) : probe (plane t)=expected t := by
  have f (m : Nat) (h : scan m=true) (p : t<m) : probe (plane t)=expected t := by
    induction m with
    | zero => omega
    | succ m ih =>
      rw [scan,Bool.and_eq_true,beq_iff_eq] at h
      by_cases e : t=m
      · exact e.symm ▸ h.1
      exact ih h.2 (by omega)
  exact f 768 checked l

theorem active (t : Nat) (i : Fin 512) (h : (expected t).testBit (pos i)=true) :
    t=368 ∧ i.val%128=122 := by
  have w : ∀i : Fin 512,(hits 122 >>> 1).testBit (pos i)=(i.val%128==122) := by
    decide +kernel
  unfold expected at h
  split at h
  · rename_i f
    rw [w,beq_iff_eq] at h
    exact ⟨f,h⟩
  simp at h

theorem only (a t : Nat) (h : Flag (strip a t)) :
    t%12=8 ∧ (a+t/12)%8192=7838 := by
  have z := found (laneAt a t) h
  rw [verify (by omega)] at z
  have q := active _ _ z
  unfold Dispatch.index at q
  simp only at q
  omega

end Three

end Rule30.Grid.Revisit.Visit
