import Rule30.TrackFlagShiftPacket

/-! Express the clock entirely by binary shifts, masks, additions,
small fixed multiples, binary logarithms and comparisons. A single
fixed parameter b specifies the strobe period 2^b. -/
namespace Rule30.TrackFlag.Slate.Shift
open Rotor.Front.Pair.Compass
open Glide (P)
open Walk (cycle)
set_option Elab.async false
set_option maxHeartbeats 2500000

def strobe (p : CTS.Program) := (Queue.data p).length+2-3+5

theorem strobeCorrect (p : CTS.Program) : P p=2^strobe p := by
  let d := (Queue.data p).length+2-3
  change 2*2^d*2^4=2^(d+5)
  rw [←Nat.pow_succ',←Nat.pow_add]

def epoch (b t : Nat) := ((t >>> b).log2 >>> 4)-1
def on (b e : Nat) := 2*b+16≤e.log2
instance (b e : Nat) : Decidable (on b e) := by unfold on;infer_instance

def start (b e : Nat) :=
  let h := 3 <<< (16*(e+1))
  (if on b e then h-(query e+1) else h) <<< b

def address (b t : Nat) : Int :=
  let e := epoch b t
  let a := start b e
  let m := 4*(e+1)
  let n := t-(a+m)
  let i := if on b e ∧ a-3≤t then 1 else 0
  let j := if on b e ∧ bit e=false ∧ 2≤n then n-1 else n
  let k := 2*m+min 8 (i+j)
  ↑t-2-↑k

theorem tick (b t : Nat) : epoch b t=(t/2^b).log2/16-1 := by
  simp only [epoch,Nat.shiftRight_eq_div_pow]

theorem check (b e : Nat) : on b e ↔ enabled (2^b) e := by
  rw [enabled,Nat.log2_two_pow];rfl

theorem startCorrect (b e : Nat) : start b e=2^b*Walk.Feed.phase (2^b) e := by
  simp only [start,check,Nat.shiftLeft_eq,queryCorrect,Walk.Feed.phase,cycle,Walk.exponent]
  rw [Nat.mul_comm]

theorem addressCorrect (b t : Nat) : address b t=Walk.Feed.address (2^b) t := by
  simp only [address,tick,startCorrect,check,bitCorrect,Walk.Feed.address,Walk.Feed.travel]

theorem route (p : CTS.Program) : address (strobe p)=Walk.Feed.path p := by
  funext t
  rw [addressCorrect,←strobeCorrect,Walk.Feed.addressCorrect]

end Rule30.TrackFlag.Slate.Shift
