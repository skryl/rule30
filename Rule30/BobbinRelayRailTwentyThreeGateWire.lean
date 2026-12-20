import Rule30.BobbinRelayRailTwentyThreeGateFind

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Gate
open RingScan Carry Shadow.Control Counter Fifteen Fifteen.Branch.Pick
open Fifteen.Branch.Pick.Short.Growth Fifteen.Branch.Pick.Short
open Ruler (frame)
open Switch
open Transit.Panel (Matches)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 512

/-!
The selector and operand are one initial cell each. A fixed polarity
on the operand and output turns the sampled cell into AND. The switch
search, pins, polarities and time grid are common to all four inputs.
-/

attribute [local irreducible] edge far

def control (k : Nat) : Int := ↑(Switch.start k+edge k : Nat)
def row (k : Nat) (s b : Bool) := raw k (edge k+s.toNat) b

theorem single (k : Nat) (b : Bool) (j : Int) (l : j≠control k) :
    row k true b j=row k false b j := by
  simp only [row,Bool.toNat_true,Bool.toNat_false,Nat.add_zero,raw,adjacent k (constant false) (edge k) j l]

private theorem distinct (k r d : Nat) (h : sensitive k (r+1) d=true)
    (l : value k r false (46*d)=value k r true (46*d)) :
    ¬ (∀ b, raw k (r+1) b=raw k r b) := by
  intro e
  unfold value at l
  rw [sensitive,value,value,e,e,l,Bool.xor_self] at h
  contradiction

theorem switch (k : Nat) (s b : Bool) :
    row k s b (control k)=(!s) := by
  have z (c : Bool) : row k true c (control k)=false := by
    rw [row,raw,if_neg (by unfold control;omega),gap,
      if_pos (by unfold control; rw [Bool.toNat_true];omega)]
  cases s with
  | true => exact z b
  | false =>
    apply (by decide : ∀u : Bool, (u=false → False) → u=true) _
    intro g
    apply distinct k (edge k) (event k) (found k).1 (closed k (event k))
    intro c
    funext j
    by_cases h : j=control k
    · change row k true c j=row k false c j
      rw [h,z]
      rw [row,raw,if_neg (by unfold control;omega)] at g ⊢
      exact g.symm
    exact single _ _ _ h

def bitAt (k r d : Nat) := value k r false (46*d)
def polarity (k : Nat) := bitAt k (edge k) (event k)
def bias (k : Nat) := polarity k ^^ bitAt k (edge k+1) (event k)
def seed (k : Nat) (s b : Bool) := row k s (b ^^ bias k)
def period (k : Nat) := span k (edge k+1) 6
def tick (k m : Nat) := 46*(event k+period k*m)

theorem pins (k : Nat) (s b : Bool) :
    seed k s b (control k)=(!s) ∧ seed k s b (-5)=(b ^^ bias k) ∧
    ∀j, j≠control k → j≠ -5 → seed k s b j=gap k (constant false) (edge k) j := by
  refine ⟨switch _ _ _,by simp [seed,row,raw],?_⟩
  intro j h l
  rw [seed]
  cases s
  · rw [row,raw,if_neg l];rfl
  rw [single _ _ _ h,row,raw,if_neg l];rfl

private theorem linear (f : Bool → Bool) (b : Bool) :
    f b=(f false ^^ ((f false ^^ f true) && b)) := by
  cases b
  · simp
  rw [Bool.and_true,←Bool.xor_assoc,Bool.xor_self,Bool.false_xor]

private theorem repeated (k r d m : Nat) (l : value k r false (46*d)=value k r true (46*d))
    (h : sensitive k (r+1) d=true) (s b : Bool) :
    value k (r+s.toNat) (b ^^ (bitAt k r d ^^ bitAt k (r+1) d))
      (46*(d+span k (r+1) 6*m))=(bitAt k r d ^^ (s && b)) := by
  cases s
  · rw [Bool.toNat_false,Nat.add_zero,Bool.false_and,Bool.xor_false]
    have e := repeat_value k r d (2*m)
    rw [show span k (r+1) 6*m=span k r 6*(2*m) by
      rw [span,span,show Switch.start k+(r+1)+6=Switch.start k+r+6+1 by omega,
        Nat.pow_succ,←Nat.mul_assoc,←Nat.mul_assoc]]
    rw [e,bitAt,bitAt]
    generalize (b ^^ (value k r false (46*d) ^^ value k (r+1) false (46*d)))=w
    cases w
    · rfl
    exact l.symm
  rw [Bool.toNat_true,Bool.true_and,repeat_value]
  have e := linear (fun z => value k (r+1) z (46*d)) (b ^^ (bitAt k r d ^^ bitAt k (r+1) d))
  rw [sensitive] at h
  rw [e,h,Bool.true_and,bitAt,bitAt]
  exact (by decide : ∀ x y z : Bool, (x ^^ (z ^^ (y ^^ x)))=(y ^^ z)) _ _ _

theorem gate (k m : Nat) (s b : Bool) :
    frame (seed k s b) (tick k m) (-6)=(polarity k ^^ (s && b)) :=
  repeated k (edge k) (event k) m (closed _ _) (found k).1 s b

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Gate
