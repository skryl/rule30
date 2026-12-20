import Rule30.GridRevisitVisitLogicGate

/-!
A true high digit is read, then gated by the three lower digits on the very next tick. With inverted output this gives the high digit of a modulo-16 decrement. The same ray later carries four-bit complemented parity.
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

namespace Nibble

def cell (a : Nat) := (0x4f08b8c8a3f108cd2acf4898d8abf50acc2a >>> (9*a))%512
def Nine (x : Tape) (m : Nat) := ∀r<9,x r=m.testBit r
def high (a : Nat) := decide (8≤a%16)
def borrow (a : Nat) := decide (a%8=0)
def odd (a : Nat) := high a ^^ ((0x96:Nat).testBit (a%8))

variable {x : Tape} {n a m : Nat}

theorem feed (h : Nine x m) (u : Trace) :
    Nine (fillTrace u x) (Repeat.manyBits u m) := by
  intro r l
  rw [fillLocalMany h u r l,Repeat.many_ok]

private theorem shift : ∀a : Fin 16,Repeat.manyBits history (cell a)%512=cell ((a.val+1)%16) := by
  decide +kernel

theorem field (a : Nat) : Nine (side 2 false a) (cell (a%16)) := by
  induction a with
  | zero =>
    have e : ∀r : Fin 9,Visit.seed 2 false r=(cell 0).testBit r.val := by decide +kernel
    exact fun r h => e ⟨r,h⟩
  | succ a ih =>
    intro r l
    rw [←add,show stack 1=history from rfl,feed ih history _ l,
      show (a+1)%16=(a%16+1)%16 by omega,←shift ⟨a%16,by omega⟩]
    rw [show 512=2^9 from rfl,Nat.testBit_mod_two_pow]
    simp only [decide_eq_true l,Bool.true_and]

def raw (a k r : Nat) := (Repeat.manyBits (Logic.lead k) (cell a)).testBit r

private theorem table (a : Fin 16) :
    raw a 8 8=high a ∧ (raw a 8 7 || raw a 8 6)=(!borrow a) ∧
    raw a 14 8=(!odd a) ∧ (high a ^^ borrow a)=high (a.val+15) := by
  revert a
  decide +kernel

theorem atRay (h : Both x n 0 2 false a) (k r : Nat) (u : k≤19) (v : r<9) :
    steps x k (n+r)=raw (a%16) k r := by
  change drop (steps x k) n r=_
  rw [Logic.record h k u]
  exact feed (field a) (Logic.lead k) _ v

theorem results (h : Both x n 0 2 false a) :
    steps x 8 (n+8)=high a ∧
    (steps x 8 (n+7) || steps x 8 (n+6))=(!borrow a) ∧
    steps x 14 (n+8)=(!odd a) ∧ (high a ^^ borrow a)=high (a+15) := by
  rw [atRay h 8 8 (by decide) (by decide),atRay h 8 7 (by decide) (by decide),
    atRay h 8 6 (by decide) (by decide),atRay h 14 8 (by decide) (by decide)]
  have t := table ⟨a%16,by omega⟩
  simpa only [high,odd,borrow,Nat.mod_mod,show a%16%8=a%8 by omega,
    show (a%16+15)%16=(a+15)%16 by omega] using t

theorem update (h : Both x n 0 2 false a) : steps x 9 (n+8)=(!high (a+15)) := by
  obtain ⟨r,c,_,u⟩ := results h
  change (steps x 8 (n+8) ^^ (steps x 8 (n+7) || steps x 8 (n+6)))=_
  rw [r,c,←u]
  cases high a <;> cases borrow a <;> rfl

theorem replace (h : Both x n 0 2 false a) (v : Bool) :
    steps (RingScan.replace (steps x 8) (n+8) v) 1 (n+8)=(v ^^ !borrow a) := by
  let y := RingScan.replace (steps x 8) (n+8) v
  change (y (n+8) ^^ (y (n+7) || y (n+6)))=_
  rw [show y (n+8)=v from if_pos rfl,
    show y (n+7)=steps x 8 (n+7) from if_neg (by omega),
    show y (n+6)=steps x 8 (n+6) from if_neg (by omega),(results h).2.1]

end Nibble

end Rule30.Grid.Revisit.Visit
