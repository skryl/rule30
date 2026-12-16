import Rule30.TagRelayApexShuttleReturn
import Rule30.DoubleTapeRemoteCode

/-! Any finite sequence of pin commands can end on the fixed
64-site remote detector. The receiver is fed by a physical guard
and a bit selected from the last landing class. -/
namespace Rule30.TagRelay.Apex.Pin.Shuttle.Load.Terminal
open Rotor.Front.Pair.Compass.DoubleTape
open HiddenTile.Holly.Home.Sixteen (Nibble Ready place placed)
set_option Elab.async false

def closing (goal : Nibble → Bool) : Table := fun m b =>
  if goal (arrive (encode m) b) then 2 else 0

def hit (goal : Nibble → Bool) (i : Nibble) := goal (arrive i (sense i))

def seed (p : Schedule) (i : Nibble) (n : Nat) (goal : Nibble → Bool) :=
  place (Stream.prefixRow (commands p) 0 n (drive (closing goal) Two.Feedback.Five.Velocity.arm)) i

theorem advance (p : Schedule) (n : Nat) (i : Nibble) :
    Sequence.eval (Stream.take (commands p) 0 n) i=position p i n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Stream.take_add,Sequence.eval_append,ih,Nat.zero_add,step]
    rfl

theorem clock (p : Schedule) (n : Nat) :
    Sequence.size (Stream.take (commands p) 0 n)=541959*n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Stream.take_add,Sequence.size_append,ih,Nat.mul_succ]
    rfl

theorem at_end (p : Schedule) (i : Nibble) (n : Nat) (goal : Nibble → Bool) :
    Ready (run (seed p i n goal) (541959*n))
      (drive (closing goal) Two.Feedback.Five.Velocity.arm) (position p i n) := by
  rw [←clock p n,←advance p n i]
  exact Sequence.send (placed _ _)

theorem observed (p : Schedule) (i : Nibble) (n : Nat) (goal : Nibble → Bool)
    (k : Nat) (l : k≤n) :
    Spool.read (run (seed p i n goal) (541959*k))=position p i k := by
  rw [←clock p k,←advance p k i]
  apply Spool.read_phase
  apply Sequence.send
  rw [seed,Stream.prefixRow,show n=k+(n-k) by omega,Stream.take_add,Sequence.lay_append]
  exact placed _ _

theorem projection (goal : Nibble → Bool) (i : Nibble) :
    act (closing goal) i=if hit goal i then 2 else 0 := by
  rw [act,choose,closing,Pin.onto,hit]

theorem coded (b : Bool) :
    let i : Nibble := if b then 2 else 0
    1<HiddenTile.Holly.Home.Sixteen.span i ∧
      (HiddenTile.Holly.Home.Sixteen.code i).testBit 0=(!b) ∧
      (HiddenTile.Holly.Home.Sixteen.code i).testBit 1=true := by decide +revert +kernel

theorem terminal (p : Schedule) (i : Nibble) (n : Nat) (goal : Nibble → Bool) :
    Remote.Terminal (seed p i n goal) (541959*(n+1)) (!(hit goal (position p i n))) := by
  have h := Pin.send (at_end p i n goal)
  rw [←run_add,←Nat.mul_succ,←act,projection] at h
  have c := coded (hit goal (position p i n))
  exact ⟨h.base,(h.word 0 (Nat.lt_trans (by decide) c.1)).symm.trans c.2.1,
    (h.word 1 c.1).symm.trans c.2.2⟩

theorem blank (p : Schedule) (i : Nibble) (n : Nat) (goal : Nibble → Bool)
    (j : Int) (h : 38≤j) : seed p i n goal j=false := by
  rw [seed,place,if_neg (by omega)]
  apply Nat.testBit_lt_two_pow
  exact Nat.lt_of_lt_of_le ((by decide +kernel : ∀r : Nibble,
    HiddenTile.Holly.Home.Sixteen.code r<2^38) i)
    (Nat.pow_le_pow_right (by decide) (by omega))

end Rule30.TagRelay.Apex.Pin.Shuttle.Load.Terminal
