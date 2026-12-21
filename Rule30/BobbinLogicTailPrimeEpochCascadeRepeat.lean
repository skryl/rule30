import Rule30.BobbinLogicTailPrimeEpochCascadeLevels

/-!
An instance whose two generated outputs are the exact inputs on
the next invocation. Both operands then visit all four assignments,
with changes produced by the ordinary first two commands of each lap.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
namespace Field.Pair.Prime.Epoch.Half.Memory.Cascade.RepeatGate
open Program.Stream
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter

set_option Elab.async false
set_option maxHeartbeats 24000000
set_option maxRecDepth 18000

def word := 0x24b8f28

def raw (y z : Bool) := 1+4*word+2^29*number y z

def walk (v : Nat) : Nat → Nat
  | 0 => v
  | n+1 => batch 31 1 clock.reverse (walk v n)

private theorem registered : ∀y z : Bool,
    (init programs true false y z >>> (31*994)) % 2147483648 = raw y z := by
  decide +kernel

private theorem step128 : ∀y z : Bool,
    walk (raw y z) 128=raw (!y) (z ^^ y) := by
  decide +kernel

def start (s : Tape) := install programs 994 true false s

theorem begins (s : Tape) : Same 31 (take 31 0 (raw (s 0) (s 1))) (start s) := by
  have h := installed (by decide : 994<4096) checked.1 true false s
  intro j l
  rw [start,←h _ l,take,take,←registered,show 2147483648=2^31 by decide,
    Nat.mul_zero,Nat.zero_add,Nat.testBit_mod_two_pow,decide_eq_true l,Bool.true_and,
    Nat.testBit_shiftRight]

theorem corresponds (s : Tape) (j : Nat) :
    Same 31 (take 31 0 (walk (raw (s 0) (s 1)) j)) (age j (start s)) := by
  induction j with
  | zero => exact begins s
  | succ j ih =>
    rw [walk,Memory.step]
    exact (batch_ok (by decide) (by decide) _ _).trans (fillLocalMany ih _)

theorem circuit (s : Tape) :
    Same 29 (age 128 (start s)) (start s) ∧
    age 128 (start s) 29=(!s 0) ∧
    age 128 (start s) 30=(s 1 ^^ s 0) := by
  have h := corresponds s 128
  rw [step128] at h
  let t := fun i => if i=0 then !s 0 else s 1 ^^ s 0
  have z : Same 31 (age 128 (start s)) (start t) := h.symm.trans (begins t)
  exact ⟨z.cut.cut.trans (addressOnly ⟨994,by decide⟩ _ _ _ _),
    z 29 (by decide),z 30 (by decide)⟩

end Field.Pair.Prime.Epoch.Half.Memory.Cascade.RepeatGate
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
