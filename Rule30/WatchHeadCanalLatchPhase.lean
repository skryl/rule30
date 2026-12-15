import Rule30.WatchHeadCanalLatchRay

/-! One constant phase for every input and every appendant.
The source lengths alter the elapsed time but leave the
profiles at the earlier date unchanged. -/
namespace Rule30.Cable.Latch
open Rotor.Front.Pair.Compass.Queue
open Flare
open Dual (copies)
open Center.Reverse (word)

def ref (n : Nat) := Focus.age (origin n) 672
def entry (a b : Bool) := launch 0 (raw a b)
def rank (n : Nat) := launch 9 (payload n true)
def age (n : Nat) (a : Bool) := rank n-entry a true
def epoch (n : Nat) := 2*age n true
def date (n : Nat) (a : Bool) := 2*age n a
def T (n : Nat) := epoch n+12

variable (n : Nat) (a b : Bool)

theorem loadedRef : (ref n).Loaded (program n) := Focus.agedLoaded _ _ (loaded n)
theorem fixedTap : (ref n).tap 10= -13 := by rw [ref,Focus.location,tap]
theorem period : (ref n).P=2 := rfl

theorem entryEq : entry a b=421+2*a.toNat+16*b.toNat := by cases a <;> cases b <;> decide +kernel

theorem rankEq : rank n=3584+4096*body (copies (n+1)) := by
  rw [rank,formula,show payload n true=true::copies (n+1) from rfl,body]
  simp only [Bool.toNat_true];omega

theorem ageEq : age n a=Focus.Path.elapsed (program n) (raw a true) 3 := by
  rw [Focus.Path.elapsed,reached];rfl

theorem arrival : entry a true+age n a=rank n := by
  rw [age,entryEq,rankEq]
  cases a <;> simp only [Bool.toNat_true,Bool.toNat_false] <;> omega

theorem early : date n true=epoch n := rfl
theorem late : date n false=epoch n+4 := by
  have p := arrival n false
  have q := arrival n true
  rw [entryEq] at p q
  simp only [Bool.toNat_true,Bool.toNat_false] at p q
  unfold epoch date;omega

theorem phase :
    word ((ref n).row (entry a b+age n true)) (-13) 9=profile a b := by
  have q := arrival n true
  rw [entryEq,rankEq] at q
  simp only [Bool.toNat_true] at q
  have p : 672+(entry a b+age n true)=codeAge a b+2^11*(2+2*body (copies (n+1))) := by
    rw [entryEq,codeAge]
    omega
  rw [ref,Focus.aged,p]
  refine Eq.trans (Dual.Guard.same ?_) (reading n a b)
  intro i l _
  exact (origin n).periodic _ 11 _ i (Int.lt_of_lt_of_le
    ((origin n).decrease 10) (by rw [tap];omega))

end Rule30.Cable.Latch
