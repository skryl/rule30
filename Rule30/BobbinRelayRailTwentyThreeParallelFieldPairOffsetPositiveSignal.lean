import Rule30.BobbinRelayRailTwentyThreeParallelFieldPairOffsetPositiveRun

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
On all eight cases the pulse is visible as a physical bit on ray 12 at tick 15, while the ordinary transition continues.
-/

namespace Field.Pair
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x s : Tape} {n i k t r : Nat} {b h : Bool} {p : Bits}

namespace Offset
open Link

variable {x s : Tape} {n : Nat} {b : Bool} {i : Fin 4}

namespace Positive

def sight : Bool → Mode → Trace
  | false,0 => digits "2002122020212221"
  | false,1 => digits "2002122020212200"
  | false,2 => digits "2002122020212121"
  | false,_ => digits "2002122020202020"
  | true,_ => digits "2002122020212222"

def sensor (b : Bool) (i : Mode) :=
  if b then hot else if i=0 ∨ i=2 then warm else cold

theorem signal (hn : 2≤n) (h : State x n b i) (d : drop x n=load s) :
    steps x 15 (n+12)=b := by
  rw [load,head] at d
  obtain ⟨w,_⟩ := Stage.unpack d
  have e : Window x n 13 (Nat.testBit (word%2^13)) := by
    intro j l
    rw [w _ (by omega),Nat.testBit_mod_two_pow,decide_eq_true l,Bool.true_and]
  have p : ∀b : Bool,∀i : Mode,examine 11 (word%2^13) [] (front b i) (sight b i)=true ∧
      4≤(front b i).length ∧ (sight b i)[15]?=some (sensor b i) ∧ (sensor b i).bit=b := by
    decide +kernel
  obtain ⟨u,v,r,t⟩ := p b i
  rw [past_irrelevant v _ _ _ (trace x n 4)] at u
  have z := examine_ok (l:=11) hn e rfl (arrive h) u
  exact (Field.extract (n:=n+12) ⟨z⟩ 15 r).trans t

theorem bit (p : Phase) (hn : 2≤n) (h : State x n b i) (d : drop x n=command p s) :
    steps x 15 (n+12)=b :=
  signal (s:=Pair.instruction (cleanup p) s) hn h d

end Positive

end Offset

end Field.Pair

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
