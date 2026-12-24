import Rule30.Period20MemoryBankSurvey

/-! Each displayed value controls a change to the next physical tap. All finite settings of the two operands and the farther register taps occur on the same orbit. -/
namespace Rule30.Period20.Memory
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 1800000

namespace Bank
open Packet (Has trit)

open Ruler (Engine site)

variable (z y : Bool)

def phaseAt (i : Nat) := (engine z y).meet (distance z y i)

def slot (i m k : Nat) := frame (input z y) (joint z y i m) (location z y (i+k))

theorem slotAt (i m k : Nat) :
    slot z y i m k=rowAt (engine z y) i (phaseAt z y i) m
      (site ((engine z y).tap (i+k))) := by
  rw [slot,joint,location,←aligned]
  rfl

theorem complete (i start n : Nat) (f : Nat → Bool) :
    ∃r : Nat, (r<2^n ∧ ∀k<n,slot z y i (start+r) k=f k) ∧
      ∀s : Nat, s<2^n ∧ (∀k<n,slot z y i (start+s) k=f k) → s=r := by
  simp only [slotAt]
  exact once (engine z y) i (phaseAt z y i) start n f

def polarity (i : Nat) :=
  (slot z y i 0 1 ^^ slot z y i 1 1) ^^ slot z y i 0 0

theorem transfer (i m : Nat) :
    slot z y i (m+1) 1 =
      (slot z y i m 1 ^^ (polarity z y i ^^ slot z y i m 0)) := by
  have p := ((engine z y).carry i (phaseAt z y i) m).2
  simp only [polarity,slotAt,rowAt,Nat.mul_zero,Nat.mul_one,Nat.zero_add,Nat.add_zero]
  dsimp only [Engine.bias,Engine.fromSite,Engine.toSite] at p
  rw [p]
  exact (show ∀a b c d : Bool,(a ^^ (b ^^ (c ^^ d)))=(a ^^ ((b ^^ d) ^^ c))
    by decide) _ _ _ _

theorem firstSlot (i m : Nat) :
    slot z y i m 0=(flag z y ^^ decide (m%2=1)) := read z y i m

theorem resample (i m : Nat) :
    slot z y i (2*m) 1=(slot z y i 0 1 ^^ decide (m%2=1)) := by
  have q := (engine z y).parity (i+1) m (phaseAt z y i)
  rw [Engine.twice,←Nat.mul_two,Nat.mul_assoc] at q
  simp only [slotAt,rowAt,Nat.mul_zero,Nat.zero_add]
  exact q

theorem later (i m : Nat) :
    joint z y i (2*m)<joint z y (i+1) (m+1) := by
  have a := (within z y i (2*m)).2
  have b := (within z y (i+1) (m+1)).1
  have u : epoch i (2*m+1)≤epoch (i+1) (m+1) := by
    rw [epoch,epoch,Nat.pow_succ,←Nat.mul_assoc beats (2^i) 2,
      ←Nat.mul_assoc 12 (beats*2^i) 2,Nat.mul_assoc (12*(beats*2^i)) 2 (m+1)]
    apply Nat.mul_le_mul_left
    omega
  omega

/-- On the even visits to i, the updated bit on the next tap
can be read on that tap's own schedule later, up to a fixed sign. -/
theorem feed (i m : Nat) :
    slot z y (i+1) (m+1) 0=
      (slot z y i (2*m) 1 ^^ (slot z y i 0 1 ^^ !flag z y)) := by
  have e : decide ((m+1)%2=1)=(!decide (m%2=1)) := by
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.not_eq_true',decide_eq_true_eq,decide_eq_false_iff_not]
    omega
  rw [firstSlot,resample,e]
  cases flag z y <;> cases decide (m%2=1) <;> cases slot z y i 0 1 <;> rfl

end Bank

end Rule30.Period20.Memory
