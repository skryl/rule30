import Rule30.BobbinRelayRailTwentyThreeParallelFieldPrimeCarryRelayCutoffIsolated

/-!
Two terminal words launch the same physical cutoff. The low
27 bits agree, while the next bit reads either polarity and the
last bit starts a write. The auxiliary arithmetic tracks exact
29-bit prefixes under arbitrarily many clock periods.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 65536

namespace Field.Pair.Prime.SixPulse.Command.Cutoff
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)
open Trio.Logic (Prefix)
open Horizon

variable {x y s : Tape} {n i j k m l t : Nat} {a : Fin 5} {b d : Bool}

namespace Duplex
def negative : Terminal := ⟨29,7,1,fun i =>
  (#[
    0x11e15b0,0xba24890,0x191f6ff0,0x20c71d0,0x16e6f3b0,0x14cfa290,0x11db1f0,0x1f226fd0,
    0x1c8301b0,0x1aceb490
  ])[i]?.getD 0⟩

def positive : Terminal := ⟨29,7,1,fun i =>
  (#[
    0x91e15b0,0x3a24890,0x11f6ff0,0xa0c71d0,0x1ee6f3b0,0xccfa290,0x91db1f0,0x17226fd0,
    0x148301b0,0x12ceb490
  ])[i]?.getD 0⟩


def panel (b : Bool) := if b then positive else negative
def test (b x : Bool) (u : Nat) :=
  (u.testBit 26 == !x) && (u.testBit 27 == b) && u.testBit 28

theorem checked (b : Bool) : (panel b).check 8 (test b)=true := by
  cases b <;> decide +kernel

theorem extent (b : Bool) : (panel b).width=29 := by cases b <;> rfl
theorem length (b : Bool) : (panel b).spare=1 := by cases b <;> rfl
theorem phase (b : Bool) : (panel b).phase=7 := by cases b <;> rfl
theorem width (b : Bool) (k : Nat) : (panel b).periods k=k+1 := by
  rw [Terminal.periods,length]

def spin (u : Nat) := Repeat.manyBits history u % 2^29
def load (u : Nat) := Repeat.manyBits Switch.two u % 2^29
def turn (u : Nat) : Nat → Nat
  | 0 => u
  | i+1 => spin (turn u i)

theorem turn_add (u i j : Nat) : turn u (i+j)=turn (turn u i) j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [←Nat.add_assoc,turn,turn,ih]

def home (b : Bool) := (panel b).cells 0

theorem fromLaunch (b : Bool) (l : k≤8) :
    turn ((panel b).cells ((panel b).periods k)) (k+1)=home b := by
  have h : ∀b : Bool, ∀k : Fin 9,
      turn ((panel b).cells ((panel b).periods k.val)) (k.val+1)=home b := by decide +kernel
  exact h b ⟨k,by omega⟩

def Alike (x y : Tape) := ∀i<29,x i=y i

theorem turn_ok {u : Nat} (q : Alike x u.testBit) (i : Nat) :
    Alike (fillTrace (stack i) x) (turn u i).testBit := by
  induction i with
  | zero => exact q
  | succ i ih =>
    rw [stack,Twin.train,fill_append]
    intro j l
    rw [turn,spin,Nat.testBit_mod_two_pow,decide_eq_true l,Bool.true_and,←Repeat.many_ok]
    exact fillLocalMany ih history j l

theorem load_ok {u : Nat} (q : Alike x u.testBit) :
    Alike (fillTrace Switch.two x) (load u).testBit := by
  intro j l
  rw [load,Nat.testBit_mod_two_pow,decide_eq_true l,Bool.true_and,←Repeat.many_ok]
  exact fillLocalMany q Switch.two j l

theorem undo {u : Trace} (q : Alike (fillTrace u x) (fillTrace u y)) : Alike x y := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro l
    have h := Machine.Fixed.delta (n:=i) (x:=x) (y:=y) u (fun j hj => ih j hj (by omega))
    rw [q i l,Bool.xor_self] at h
    revert h
    cases x i <;> cases y i <;> decide

theorem reserve_ok {u v : Nat} (q : turn u i=v) :
    Alike (reserve i v.testBit) u.testBit := by
  apply undo (u:=stack i)
  rw [reserve,Repeat.packed]
  intro j l
  exact ((turn_ok (u:=u) (x:=u.testBit) (fun _ _ => rfl) i j l).trans
    (congrArg (fun z : Nat => z.testBit j) q)).symm

end Duplex

end Field.Pair.Prime.SixPulse.Command.Cutoff
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
