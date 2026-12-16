import Rule30.CopperFlagCopy

/-! Despite the extra pass of generated writes on the short branch,
the elapsed Binary strobe counts coincide at the guarded read. -/
namespace Rule30.Copper.Flag
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock Top)
open Ruler (frame)
open DoubleTape (Returns)
open Pulse (Word)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age elapsed body)

variable (n : Nat)

def strobe (n : Nat) (b : Bool) := elapsed program (input n b)
def epoch (n : Nat) := strobe n false (count n)

theorem lives (b : Bool) (i : Nat) (l : b=true ∨ i≤count n) :
    live program (input n b) (i+1) := by
  intro j u
  rcases l with rfl|e
  · exact (liveLong n j).1
  by_cases k : j<count n
  · exact (clear n b j k).1
  rw [show j=count n by omega,←current,generated]
  exact fun h => List.cons_ne_nil _ _ h

theorem sizeBlank : body (rep blank n)+1=2^(7*n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [rep,Queue.Binary.appended,Nat.mul_succ,Nat.pow_add,
      show blank.length=7 from rfl,show body blank=127 from rfl]
    omega

theorem gap : age 0 (input n true)=age 0 (input n false)+2^(count n+1) := by
  have a : body (extension n true)=2^pass n := by
    rw [show extension n true=jump++rep blank n from rfl,Queue.Binary.appended,
      show body jump=16 from rfl,show jump.length=4 from rfl,pass,Nat.pow_add,←sizeBlank]
    omega
  rw [age,age,input,input,show extension n false=[] from rfl,List.append_nil,
    Queue.Binary.appended,a,lengthStem,←Nat.pow_add,count,Nat.pow_succ]
  omega

theorem growth :
    age (count n) (produced n true)=age (count n) (produced n false)+2^(count n+1) := by
  rw [age,age,Nat.pow_succ,←Nat.mul_add]
  congr 1
  simp [produced,body];omega

theorem common (b : Bool) : strobe n b (count n)=epoch n := by
  cases b
  · rfl
  change age (count n) (current n true (count n)).tape-age 0 (input n true)=
    age (count n) (current n false (count n)).tape-age 0 (input n false)
  rw [generated,generated,gap]
  change age (count n) (produced n true)-_=age (count n) (produced n false)-_
  rw [growth];omega

theorem rawAge (b : Bool) : age 0 (input n b)+epoch n=age (count n) (produced n b) := by
  let c : Clock := { QueueVeto.Generated.ref with E := age 0 (input n b) }
  have e : age 0 (input n b)+strobe n b (count n)=age (count n) (current n b (count n)).tape :=
    (Queue.Binary.reaches (c:=c) rfl
      (show live program (input n b) (count n) from
        fun j l => lives n b (count n) (Or.inr (Nat.le_refl _)) j (by omega))).2.1
  rw [common,generated] at e
  exact e

theorem odd : epoch n%2=1 := by
  have e := rawAge n false
  have u : age 0 (input n false)%2=1 := Queue.Binary.digit 0 _
  have v : 2∣age (count n) (produced n false) :=
    Nat.dvd_trans (Nat.pow_dvd_pow 2 (show 1≤count n by unfold count stage;omega))
      (Queue.Binary.aligned ..)
  omega

end Rule30.Copper.Flag
