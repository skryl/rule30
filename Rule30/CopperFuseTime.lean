import Rule30.CopperFuseSource

/-! For each b, the elapsed strobe count at K is the same for either a.
It has a closed formula from the two fixed code words and n. -/
namespace Rule30.Copper.Fuse
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock Top)
open Ruler (frame)
open DoubleTape (Returns)
open Pulse (Word)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age elapsed body)
open Flag (program cfg mark carries detected cell blank emit pad boot lead carrier data rep)
open Duo (active negative)
def strobe (n : Nat) (a b : Bool) := elapsed program (input n a b)
def epoch (n : Nat) (b : Bool) := strobe n false b (count n)

variable (n : Nat) (a b : Bool)

theorem gap : age 0 (input n true b)=age 0 (input n false b)+2^(count n+1) := by
  have h : body (extension n true)=2^pass n := by
    rw [extension,extra,show Flag.extension (n+2) true=Flag.jump++rep blank (n+2) from rfl,
      Queue.Binary.appended,show body Flag.jump=16 from rfl,show Flag.jump.length=4 from rfl,
      Flag.pass,Nat.pow_add,←Flag.sizeBlank]
    omega
  rw [age,age,input,input,show extension n false=[] from rfl,List.append_nil,
    Queue.Binary.appended,h,lengthStem,←Nat.pow_add,count,Nat.pow_succ]
  omega

theorem growth : age (count n) (payload n true b)=
    age (count n) (payload n false b)+2^(count n+1) := by
  have h : ∃v,payload n true b=true::v ∧ payload n false b=false::v := by
    cases b <;> exact ⟨_,rfl,rfl⟩
  obtain ⟨v,g,f⟩ := h
  rw [g,f,age,age,Nat.pow_succ,←Nat.mul_add]
  congr 1
  simp [body];omega

theorem common : strobe n a b (count n)=epoch n b := by
  cases a
  · rfl
  change age (count n) (current n true b (count n)).tape-age 0 (input n true b)=
    age (count n) (current n false b (count n)).tape-age 0 (input n false b)
  rw [generated,generated,gap]
  change age (count n) (payload n true b)-_=age (count n) (payload n false b)-_
  rw [growth];omega

theorem rawAge : age 0 (input n a b)+epoch n b=age (count n) (payload n a b) := by
  let c : Clock := { Flag.ref with E := age 0 (input n a b) }
  have e : age 0 (input n a b)+strobe n a b (count n)=age (count n) (current n a b (count n)).tape :=
    (Queue.Binary.reaches (c:=c) rfl
      (show live program (input n a b) (count n) from fun j l => alive n a b j (by omega))).2.1
  rw [common,generated] at e
  exact e

theorem odd : epoch n b%2=1 := by
  have e := rawAge n false b
  have u : age 0 (input n false b)%2=1 := Queue.Binary.digit 0 _
  have v : 2∣age (count n) (payload n false b) :=
    Nat.dvd_trans (Nat.pow_dvd_pow 2 (show 1≤count n by unfold count stage;omega))
      (Queue.Binary.aligned ..)
  omega

theorem formula : epoch n b=age (count n) (payload n false b)-age 0 (stem n b) := by
  have e := rawAge n false b
  rw [input,show extension n false=[] from rfl,List.append_nil] at e
  omega

end Rule30.Copper.Fuse
