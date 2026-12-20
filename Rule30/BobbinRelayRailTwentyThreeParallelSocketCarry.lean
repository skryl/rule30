import Rule30.BobbinRelayRailTwentyThreeParallelSocketRead
import Rule30.BobbinRelayRailTwinStageRacePlain

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
The first 47 rays of an adder tile at phase 14 or 16.
The next tick emits its carry at ray 46. Seven ticks after
initialization the same orbit emits the sum at ray 36.
The 17-ray receiver begins at ray 47 with common stock.
-/

namespace Socket
open Fifteen Branch Pick Short Twin Stage Race Growth
open Carry Shadow.Control Counter

def cut (c a b : Bool) := work a b (14+2*c.toNat)
def seed (c a b : Bool) (s : Tape) :=
  Rec.concat (cut c a b).testBit 47 (stock .noRise s)

theorem same (c a b : Bool) (s : Tape) : drop (seed c a b s) 47=stock .noRise s :=
  Rec.tail _ _ _

theorem generated (c a b : Bool) (s : Tape) :
    push (seed c a b s) 46=Parallel.carry c a b ∧
    (seed c a b s 46 && Parallel.carry c a b)=false := by
  let x := (cut c a b).testBit
  have e (i : Nat) (h : i<47) : seed c a b s i=x i := if_pos h
  change push (seed c a b s) (44+2)=_ ∧ _
  rw [push,e 46 (by decide),e 45 (by decide),e 44 (by decide)]
  clear e
  unfold x
  revert c a b;decide +kernel

theorem total (c a b : Bool) (s : Tape) :
    steps (seed c a b s) 7 36=sum c a b := by
  have r : Window (seed c a b s) 0 47 (cut c a b).testBit := by
    intro i h
    rw [Nat.zero_add]
    exact if_pos h
  have k (c a b : Bool) :
      (Repeat.manyBits (List.replicate 7 cold) (cut c a b)).testBit 36=sum c a b := by
    decide +revert +kernel
  have a' (j : Nat) : ∀ i<47, steps (seed c a b s) j i=steps (cut c a b).testBit j i := by
    induction j with
    | zero => simpa only [Window,Nat.zero_add] using r
    | succ j ih => exact Rec.pushSame ih
  have t := Repeat.before (cut c a b).testBit 0 7
  rw [show trace _ 0 7=List.replicate 7 cold by rfl,
    show drop (cut c a b).testBit 0=(cut c a b).testBit by funext i; simp [drop],
    Repeat.many_ok] at t
  rw [a' 7 36 (by decide),←k]
  exact congrFun t 36

theorem result (c a b : Bool) (s : Tape) :
    Primed (steps (seed c a b s) 4) 64 Pick.pulse 0
      (Turn.lead (!Parallel.carry c a b)) ∧
    drop (steps (seed c a b s) 4) 64=s := by
  have h := launch (n:=45) (same c a b s)
  have e (x y : Bool) (u : (x && y)=false) : value .noRise x y=(!y) := by
    cases x <;> cases y <;> revert u <;> decide
  rw [(generated c a b s).1,e _ _ (generated c a b s).2] at h
  exact h

theorem trial (a v : Bool) (s : Tape) :
    let y := RingScan.replace (push (seed false a a s)) 46 v
    Primed (steps y 3) 64 Pick.pulse 0 (Turn.lead (!v)) ∧
    drop (steps y 3) 64=s := by
  have h : seed false a a s 45=false ∧ seed false a a s 46=false := by
    cases a <;> constructor <;> rfl
  exact diagnostic (n:=45) (same _ _ _ _) h.1 h.2 v

end Socket

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
