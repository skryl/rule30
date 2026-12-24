import Rule30.CouplerStripeSelectBankRelayBoard

/-! Compile the two freely chosen lower bits and the computed
upper bit into a simultaneous reading at the next phase zero.
The only additional program step has fixed duration. Its polarity
is computed without the incoming address or the program result. -/
namespace Rule30.WriteChain.Select.Bank.Relay
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Carrier (ray)
open Gate (Op)
open Strip.Head.Train.Compare.Order.Bridge.Bank
open Rule30.WriteChain.Bank
open Rule30.WriteChain.Bank.ClockLoad (coordinates digits)

attribute [local irreducible] Degree.initial Projection.correction Select.Bank.lag Carrier.ray

def correct (xs : List Op) (e : Bool) := xs++[Op.put 0 ⟨true,false,e⟩]

def handoff (xs : List Op) := date (correct xs false) 2

def wait (xs : List Op) := (4-handoff xs%4)%4

def startAt (xs : List Op) := handoff xs+wait xs

def pair (a b : Bool) : Nat → Bool := fun n => if n=0 then a else b

def lowerBits (xs : List Op) (a b : Bool) :=
  Degree.initial (handoff xs) (wait xs) (pair a b) 2

def polarity (xs : List Op) (a b : Bool) :=
  Projection.correction (handoff xs) 2 (lowerBits xs a b) (wait xs)

def build (xs : List Op) (a b c : Bool) :=
  Select.Bank.seed (correct xs (polarity xs a b)) 2 (lowerBits xs a b) c

theorem equalTime (xs : List Op) (e : Bool) : date (correct xs e) 2=handoff xs := by
  have h : Gate.elapsed (correct xs e)=Gate.elapsed (correct xs false) := by
    rw [correct,correct,addTime,addTime]
    rfl
  rw [handoff,date,date,(Select.Bank.aligned _).1,(Select.Bank.aligned _).1,h]

theorem corrects (xs : List Op) (e c : Bool) :
    Gate.follow (correct xs e) c=(Gate.follow xs c ^^ e) := by
  induction xs generalizing c with
  | nil => cases c <;> rfl
  | cons r xs ih =>
    rw [correct,List.cons_append,Gate.follow,Gate.follow]
    exact ih _

theorem initial (xs : List Op) (a b c : Bool) :
    installed (build xs a b c) (handoff xs) 2 (lowerBits xs a b)
      (Gate.follow xs c ^^ polarity xs a b) := by
  have h := Select.Bank.loaded (correct xs (polarity xs a b)) 2 (lowerBits xs a b) c
  rw [corrects,equalTime] at h
  exact h

theorem prepared (xs : List Op) (a b c : Bool) :
    digits (ray (build xs a b c) (startAt xs))=(a,b,Gate.follow xs c) := by
  have m := initial xs a b c
  have d (i : Nat) (l : i<2) :
      ray (build xs a b c) (startAt xs) (tap i)=pair a b i :=
    (Projection.lower m l (wait xs)).trans
      (Degree.recover (handoff xs) (wait xs) (pair a b) 2 i l)
  have h := Projection.top m (wait xs)
  change _=((Gate.follow xs c ^^ polarity xs a b) ^^ polarity xs a b) at h
  rw [Bool.xor_assoc,Bool.xor_self,Bool.xor_false] at h
  obtain ⟨p,q,r⟩ := coordinates defect
  change tap 0=30 at p
  change tap 1=118 at q
  change tap 2=214124 at r
  have f := d 0 (by decide)
  have e := d 1 (by decide)
  rw [p] at f
  rw [q] at e
  rw [r] at h
  exact Prod.ext f (Prod.ext e h)

theorem alignedStart (xs : List Op) :
    handoff xs≤startAt xs ∧ startAt xs≤handoff xs+3 ∧ startAt xs%4=0 := by
  unfold startAt wait
  omega

end Rule30.WriteChain.Select.Bank.Relay
