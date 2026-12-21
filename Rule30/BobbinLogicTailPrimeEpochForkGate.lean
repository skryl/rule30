import Rule30.BobbinLogicTailPrimeEpochForkAddress

/-!
An arbitrary formula selects a register and executes a specified
binary gate with an independent operand there. Every input cell is
a fixed constant, a positive formula pin, or a unary function of
the independent operand. No reception date depends on the inputs.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.EpochFork
open Rule30.Carrier (ray Agree)

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 3000000


open TwentyThree.ArrayBit.Parallel.Field.Pair.Prime.Epoch.Half.Memory.Indexed
open Rule30.Pulse.Five (Formula)
open Rule30.Complexity
open Registers
namespace Gate

variable {α : Type}
abbrev Function := Bool → Bool → Bool
def receiver (f : Function) (a : Bool) : Row := fun j =>
  if j< -180 then stock j else (table (f a false) (f a true)).testBit (j+180).toNat
def input (r : Formula α) (f : Function) (v : α → Bool) (a : Bool) :=
  West.place r 65 (receiver f a) v
def time (r : Formula α) := West.start r+138

theorem contact (r : Formula α) (f : Function) (v : α → Bool) (a : Bool) :
    Program (ray (input r f v a) (West.start r)) (f a false) (f a true) (r.eval v) := by
  constructor
  · intro i l
    rw [Transit.West.shift,input,West.contactAt _ _ _ _ _ (by omega),
      if_neg (by omega),receiver,if_pos (by omega)]
    unfold stock wind
    rw [show (i+-180)%36=i%36 by omega]
  intro j l
  rw [Transit.West.shift,input,West.contactAt _ _ _ _ _ (by omega),
    receiver,if_neg (show ¬(↑j+-180:Int)< -180 by omega),show (↑j+-180+180:Int).toNat=j by omega]
  by_cases q : j=245
  · subst j
    rw [if_pos (by decide)]
    generalize f a false=u
    generalize f a true=w
    cases u <;> cases w <;> cases r.eval v <;> decide
  rw [if_neg (by omega),load,Nat.testBit_or,Nat.testBit_shiftLeft,decide_eq_false (show ¬j≥245 by omega),Bool.false_and,
    Bool.or_false]

theorem finite (r : Formula α) (f : Function) (v : α → Bool) (a : Bool) :
    Tail (input r f v a) (6+West.start r) 2 ∧
    (∀i : Int,57-West.delta r<i → input r f v a i=false) := by
  refine ⟨?_,fun i l => West.far r 65 (receiver f a) v i l⟩
  apply recover
  intro k l
  rw [edge,show 2+West.start r=0+3*(16*West.count r+142) by unfold West.start;omega,
    period,Transit.Wake.start,input,West.contactAt _ _ _ _ _ (by omega),
    if_neg (by omega),receiver,if_pos (by omega)]

theorem pins (r : Formula α) (f : Function) (i : Int) :
    (∃p : Positive.Pin α,∀v a,input r f v a i=Positive.load v p) ∨
    (∃g : Bool → Bool,∀v a,input r f v a i=g a) :=
  West.projection r (fun a => Transit.West.shift (receiver f a) (65-8)) (i+(8-65))

theorem output (r : Formula α) (f : Function) (v : α → Bool) (a : Bool) (j : Nat) :
    reading (input r f v a) (time r+6*j) (r.eval v) (value (f a (r.eval v)) j) := by
  have q := ((contact r f v a).execute j).shift
  rwa [←Nat.add_assoc,show pick (r.eval v) (f a false) (f a true)=f a (r.eval v) by
    cases r.eval v <;> rfl] at q

theorem write (r : Formula α) (f : Function) (v : α → Bool) (a : Bool) (j : Nat) :
    let y := ray (input r f v a) (time r)
    slot y 0=9 ∧ slot y 1=↑(address (r.eval v)) ∧ slot y 2=↑(far (r.eval v)) ∧
    ray y (6*j) (slot y 1)=value (f a (r.eval v)) j := by
  have q := (contact r f v a).write j
  rw [time,Carrier.add]
  rwa [show pick (r.eval v) (f a false) (f a true)=f a (r.eval v) by
    cases r.eval v <;> rfl] at q

end Gate
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.EpochFork
