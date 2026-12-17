import Rule30.GridLogicCone

/-! Read one site across every program at once. -/
namespace Rule30.Grid.Logic
open Plan.Packed (ones ones_bit bit)
open Rotor.Front.Pair.Compass.Four (stripe)
open Wire (Digits)

def slice (z i : Nat) := (z >>> (lanes*i)) &&& ones lanes
def target (s : Input) := stripe s.val 16

theorem slice_bit (p : Library) (d : Nat) (k : Key) (s : Input) (w : Digits)
    (t n i : Nat) (l : i<n) :
    (slice (result p s d t n) i).testBit k.val=
      run (board p d k s w) t (-(d:Int)-9+↑t+↑i) := by
  have e := observed p d k s w t n i l
  have h : k.val<lanes := k.isLt
  rw [slice,Nat.testBit_and,Nat.testBit_shiftRight,ones_bit,
    decide_eq_true h,Bool.and_true]
  exact e

theorem target_bit (s : Input) (k : Key) :
    (target s).testBit k.val=value k s :=
  stripe.correct _ 16 _ k.isLt

theorem high_bit (p : Library) (d : Nat) (k : Key) (s : Input) (w : Digits)
    (t n i : Nat) (l : i<n) (h : slice (result p s d t n) i=target s) :
    run (board p d k s w) t (-(d:Int)-9+↑t+↑i)=value k s := by
  rw [←slice_bit _ _ _ _ _ _ _ _ l,h,target_bit]

theorem low_bit (p : Library) (d : Nat) (k : Key) (s : Input) (w : Digits)
    (t n i : Nat) (l : i<n) (h : slice (result p s d t n) i=0) :
    run (board p d k s w) t (-(d:Int)-9+↑t+↑i)=false := by
  rw [←slice_bit _ _ _ _ _ _ _ _ l,h,Nat.zero_testBit]

theorem complement (p : Library) (d : Nat) (k : Key) (s : Input) (w : Digits)
    (t n i : Nat) (l : i<n)
    (h : slice (result p s d t n) i=(target s ^^^ ones lanes)) :
    (!run (board p d k s w) t (-(d:Int)-9+↑t+↑i))=value k s := by
  have q : k.val<lanes := k.isLt
  rw [←slice_bit _ _ _ _ _ _ _ _ l,h,Nat.testBit_xor,target_bit,ones_bit,
    decide_eq_true q,Bool.xor_true,Bool.not_not]

end Rule30.Grid.Logic
