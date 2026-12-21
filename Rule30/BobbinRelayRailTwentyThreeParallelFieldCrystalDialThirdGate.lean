import Rule30.BobbinRelayRailTwentyThreeParallelFieldCrystalDialThird

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
The mixed Boolean difference at the target flips in one tick. Choose
the earlier or later row by a property of the fixed panel, independently
of its operands. The resulting action is a signed controlled-controlled
NOT at a common site and time.
-/

namespace Field.Crystal.Dial
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x s : Tape} {n i k t r l m w j : Nat} {u v z a b : Trace}

namespace Third
abbrev Fn := Bool → Bool → Bool

def mixed (f : Fn) := f false false ^^ f false true ^^ f true false ^^ f true true

def mask (p : Source) (k : Nat) (a b : Bool) :=
  selector p k a || (operand p k a ^^ b)

def shifted (f g : Fn) : Fn := fun a b => f a b ^^ g a b

def later (p : Source) (k : Nat) := !mixed (sourceBit p k)

def table (p : Source) (k : Nat) :=
  if later p k then shifted (sourceBit p k) (mask p k) else sourceBit p k

theorem active (p : Source) (k : Nat) : mixed (mask p k)=true := by
  unfold mixed mask selector
  generalize Wire.polarity p k=v
  generalize operand p k false=f
  generalize operand p k true=t
  cases v <;> cases f <;> cases t <;> rfl

theorem product (p : Source) (k : Nat) : mixed (table p k)=true := by
  have g (f r : Fn) : mixed (shifted f r)=(mixed f ^^ mixed r) := by
    unfold mixed shifted
    generalize f false false=x₀
    generalize f false true=x₁
    generalize f true false=x₂
    generalize f true true=x₃
    generalize r false false=y₀
    generalize r false true=y₁
    generalize r true false=y₂
    generalize r true true=y₃
    exact (by decide : ∀a b c d i j l m : Bool,
      ((a ^^ i) ^^ (b ^^ j) ^^ (c ^^ l) ^^ (d ^^ m))=
      ((a ^^ b ^^ c ^^ d) ^^ (i ^^ j ^^ l ^^ m))) _ _ _ _ _ _ _ _
  rw [table,later]
  split
  · rename_i h
    rw [g,active,Bool.xor_true]
    exact h
  rename_i h
  simp at h
  exact h

def invertA (f : Fn) := f false false ^^ f false true
def invertB (f : Fn) := f false false ^^ f true false
def invertC (f : Fn) := f false false ^^ (invertA f && invertB f)

def vote (f : Fn) (a b c : Bool) :=
  (c ^^ invertC f) ^^ ((a ^^ invertA f) && (b ^^ invertB f))

theorem algebra (f : Fn) (h : mixed f=true) (a b c : Bool) : (f a b ^^ c)=vote f a b c := by
  cases a <;> cases b <;> unfold vote invertC invertA invertB <;> unfold mixed at h <;>
    generalize f false false=u at * <;> generalize f false true=v at * <;>
    generalize f true false=w at * <;> generalize f true true=z at * <;> decide +revert

def result (p : Source) (k : Nat) (a b c : Bool) := vote (table p k) a b c

theorem deliver (p : Source) (k : Nat) (a b c : Bool) :
    (if later p k then push (flow p k a b c) else flow p k a b c) (output p k)=
      result p k a b c := by
  rw [result,←algebra _ (product p k)]
  by_cases e : later p k=true
  · rw [if_pos e,output,push,first,second,Bool.or_comm,table,if_pos e]
    change (flow p k a b c (output p k) ^^ mask p k a b)=(shifted (sourceBit p k) (mask p k) a b ^^ c)
    rw [third,shifted]
    exact (by decide : ∀x y z : Bool,(x ^^ y ^^ z)=(x ^^ z ^^ y)) _ _ _
  rw [if_neg e,table,if_neg e,third]

end Third

end Field.Crystal.Dial

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
