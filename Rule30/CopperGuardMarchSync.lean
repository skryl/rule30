import Rule30.CopperGuardMarchLive

/-!
The meeting times agree exactly, including initial-age calibration.
A single periodic reference supports every size. The polarity offset
depends only on command index, independently of the input word.
-/
namespace Rule30.Copper.GuardMarch
open Rotor.Front.Pair.Compass
open Queue.Binary (body age elapsed)
open Queue.Fast (Clock Top)
open Queue.Flare.Focus.Path (state)
open Queue.Tower.Sentry
open Pulse (Word)
open Watched.Control.Motion.Vault (Ray.walk)

theorem dyad (j : Nat) : 384*2^j%13≠0 := by
  induction j with
  | zero => decide
  | succ j ih => rw [Nat.pow_succ,←Nat.mul_assoc];omega

def header := Canal.lay (-1) 4 0x2ff
theorem crown : Top header 0 0x2ff := Canal.upper _ _ _

def clock : Clock where
  x := header
  d := 0
  P := 384
  E := 0
  B j := Copper.locate header 0 (-1) (384*2^j)
  H := crown.returns (k:=0) (by decide +kernel)
  L j := Copper.found (Canal.lower (-1) 4 _) (by decide) (dyad j)

def stamp (n : Nat) (b : Bool) := Queue.Binary.elapsed program (input n b)
def time (n : Nat) (b : Bool) (i : Nat) := 384*stamp n b i
def rank (n : Nat) := count n+1
def ray (n : Nat) := clock.tap (rank n)
def bias (n : Nat) := if clock.row (2^count n) (ray n) then 0 else 2^rank n
def entry (n : Nat) (w : Word) := bias n+age 0 w
def original (n : Nat) (w : Word) := clock.row (entry n w)
def delay (n : Nat) := age (count n) (produced n false)-age 0 (input n false)
def tick (n : Nat) := 384*delay n

theorem gap (n : Nat) : age 0 (input n true)=age 0 (input n false)+2^rank n := by
  have h := (lengthInput n).1
  have a : input n true=GuardMeet.extension (input n false) (count n) := by
    rw [GuardMeet.extension,show count n-(input n false).length-1=1 by omega]
    simp [input,flag]
  rw [a,age,age,GuardMeet.growth _ (by omega),rank,Nat.pow_succ,Nat.pow_zero,Nat.one_mul,Nat.one_mul]
  omega

theorem outputGap (n : Nat) :
    age (count n) (produced n true)=age (count n) (produced n false)+2^rank n := by
  rw [age,age,rank,Nat.pow_succ,←Nat.mul_add]
  congr 1
  simp only [produced,body,Bool.toNat_true,Bool.toNat_false]
  omega

theorem sync (n : Nat) (b : Bool) : stamp n b (count n)=delay n := by
  unfold stamp Queue.Binary.elapsed
  change age (count n) (current n b (count n)).tape-age 0 (input n b)=_
  rw [generated]
  change age (count n) (produced n b)-age 0 (input n b)=_
  cases b
  · rfl
  rw [outputGap,gap,Nat.add_sub_add_right]
  rfl

theorem launch (n : Nat) (b : Bool) :
    age 0 (input n b)+delay n=age (count n) (produced n b) := by
  have z := (Queue.Binary.reaches (c:={clock with E:=age 0 (input n b)}) rfl
    (lives n b (count n) (Or.inr (by unfold finish;omega)))).2.1
  change age 0 (input n b)+stamp n b (count n)=age (count n) (current n b (count n)).tape at z
  rw [sync,generated] at z
  exact z

theorem skew (n : Nat) : entry n (input n true)=entry n (input n false)+2^rank n := by
  rw [entry,entry,gap,Nat.add_assoc]

theorem edge (n : Nat) :
    Rightmost (original n (input n true)) (original n (input n false)) (ray n) := by
  rw [original,skew]
  exact clock.front _ _

theorem east (n : Nat) : ray n≤0 := by
  change 0-↑(clock.distance (rank n))≤(0:Int)
  omega

theorem preset (n : Nat) :
    clock.row (bias n+2^count n) (ray n)=true := by
  rw [bias]
  split
  · rename_i e
    rw [Nat.zero_add,e]
  rename_i e
  rw [Nat.add_comm]
  have a := (clock.front (2^count n) (rank n)).1
  change clock.row _ (ray n)≠clock.row _ (ray n) at a
  rw [Bool.eq_not_of_ne a,Bool.eq_false_iff.mpr e]
  rfl

theorem phase (k : Nat) (b : Bool) (w : Word) :
    age k (b::w)=2^k+2^(k+1)*(3+b.toNat+2*body w) := by
  rw [age,body,Nat.pow_succ,Nat.mul_assoc]
  calc
    _ = 2^k*(1+2*(3+b.toNat+2*body w)) := by congr 1;omega
    _ = _ := by rw [Nat.mul_add _ 1,Nat.mul_one]

theorem bit (n : Nat) (b : Bool) :
    Ruler.frame (original n (input n b)) (tick n) (ray n)=b := by
  change Ruler.frame (clock.row (entry n (input n b))) (clock.P*delay n) (ray n)=_
  rw [←clock.add,entry,Nat.add_assoc,launch,produced,phase,←Nat.add_assoc]
  unfold ray rank
  rw [clock.stride]
  have e := preset n
  unfold ray rank at e
  rw [e]
  cases b <;> simp [Bool.toNat] <;> omega

end Rule30.Copper.GuardMarch
