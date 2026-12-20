import Rule30.BobbinRelayRailTwentyThreeParallelFieldPairArm

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
A generated marker feeds the first command of the aligned block recognizer. A distinct diagnostic reassigns just the command cell. Remaining stock and timing are identical for both values.
-/

namespace Field.Pair
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x s : Tape} {n i k t r : Nat} {b h : Bool} {p : Bits}

namespace Arm
open Link

variable {x s : Tape} {n : Nat} {b h : Bool}

abbrev Phase := BoundaryPin.Phase
def load (p : Phase) (s : Tape) := stock (drop (BoundaryPin.slot p false s) 1)
def next (p : Phase) (b : Bool) :=
  BoundaryPin.encode (Fifo.Return.Calls.Tail.Boundary.Four.table p b 0)

theorem enter (p : Phase) (hn : 2≤n) (f : Mark x n (register b)) (d : drop x n=load p s) :
    let y := steps x 42
    Mark y (n+60) armed ∧ drop y (n+60)=BoundaryPin.slot p b s := by
  rw [load] at d
  obtain ⟨m,q,e⟩ := drive hn f d
  refine ⟨m,?_⟩
  funext j
  rw [BoundaryPin.selectPin]
  cases j with
  | zero => exact q
  | succ j =>
    rw [if_neg (by omega)]
    rw [drop,show n+60+(j+1)=n+61+j by omega,show j+1=1+j by omega]
    exact congrFun e j

theorem run (p : Phase) (hn : 2≤n) (f : Mark x n (register b)) (d : drop x n=load p s) :
    steps x 42 (n+60)=b ∧ steps x 49 (n+66)=(!b) ∧
    Mark (steps x 565) (n+843) (label (next p b)) ∧ drop (steps x 565) (n+843)=s := by
  obtain ⟨u,g⟩ := enter p hn f d
  obtain ⟨q,r,t,v⟩ := BoundaryPin.step (i:=0) p (by omega) u g
  rw [BoundaryPin.low,decide_eq_true (by rfl),Bool.and_true] at r
  have e := congrArg Bool.not r
  rw [Bool.not_not] at e
  rw [show 49=42+7 by decide,show 565=42+523 by decide,steps_add,steps_add x 42 523]
  exact ⟨q,e,t,v⟩

theorem assign (p : Phase) (hn : 2≤n) (f : Mark x n (register b)) (d : drop x n=load p s)
    (z : Bool) :
    let y := RingScan.replace (steps x 42) (n+60) z
    steps y 7 (n+66)=(!z) ∧
    Mark (steps y 523) (n+843) (label (next p z)) ∧ drop (steps y 523) (n+843)=s := by
  obtain ⟨u,g⟩ := enter p hn f d
  let y := RingScan.replace (steps x 42) (n+60) z
  have m : Mark y (n+60) armed := ⟨Race.Guard.agree (by omega) u.future
    (fun _ l => (if_neg (Nat.ne_of_lt l)).symm)⟩
  have e : drop y (n+60)=BoundaryPin.slot p z s := by
    funext j
    rw [BoundaryPin.selectPin]
    by_cases l : j=0
    · subst j
      exact if_pos rfl
    have v := congrFun g j
    rw [BoundaryPin.selectPin,if_neg l] at v
    unfold y
    rw [if_neg l,drop,RingScan.replace,if_neg (by omega : n+60+j≠n+60)]
    exact v
  obtain ⟨_,r,t,v⟩ := BoundaryPin.step (i:=0) p (by omega) m e
  rw [BoundaryPin.low,decide_eq_true (by rfl),Bool.and_true] at r
  have q := congrArg Bool.not r
  rw [Bool.not_not] at q
  exact ⟨q,t,v⟩

end Arm

end Field.Pair

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
