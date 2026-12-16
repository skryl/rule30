import Rule30.TideKernelLane
import Rule30.PentaMatchTideAlarm

/-! Identify the concrete packed initial words. A second lane starts
immediately after the optional intervention on the generated singleton. -/
namespace Rule30.Penta.Match.Tide
open Rotor.Front.Pair.Compass
open Queue.Fast (Top)
open Queue.Flare
open Rule30.TideKernel
open DoubleRelay.Bobbin.Track
set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 800000
variable {x : Row} {t u n v d : Nat}

def word (b : Bool) : Nat := if b then 3710851765141 else 3710877519780

theorem sourceWord (b : Bool) : Top (raw b) (-39) (word b) := by
  rw [actual,q.fromSeed,stepSize]
  have e : Watched.Control.Motion.Vault.Ray.walk 0x28000000000 (32*phase b+1)=word b := by
    cases b <;> decide +kernel
  rw [←e]
  exact blank.run _

theorem sourceLane (b : Bool) :
    Lane (Tidepool.input (data b)) (word b <<< 2) := by
  intro i
  refine Tidepool.tape (n:=i+1) ?_ i (by omega)
  intro j _
  rw [data,show (↑j:Int)-39= -39+↑j by omega]
  exact sourceWord b j

def interventionRow (x : Row) (flip : Bool) :=
  if flip then Quiet.Beam.veto x 97120 97128 else run x 97120

theorem working (h : Tidepool.Pool x) : Drives x 0 := by
  intro t
  rw [Nat.zero_add,Tidepool.neighborhood h]

theorem continuous (h : Tidepool.Pool x) (flip : Bool) :
    Drives (interventionRow x flip) 1 := by
  intro j
  cases flip
  · rw [interventionRow,if_neg (by decide),←run_add,Tidepool.neighborhood h,
        Tidepool.drive,Tidepool.drive,show (97120+j)%11=(1+j)%11 by omega]
  rw [interventionRow,if_pos rfl]
  by_cases z : j≤10
  · rw [Tidepool.clear _ _ _ (by omega),Tidepool.neighborhood h,
        Tidepool.drive,Tidepool.drive,show (97120+j)%11=(1+j)%11 by omega]
  have q := Tidepool.resetAfter h date.aligned date.remote
  have r := Tidepool.neighborhood q (j-10)
  rw [←run_add,Nat.add_sub_of_le (by omega)] at r
  rw [r,Tidepool.drive,Tidepool.drive,show (j-10)%11=(1+j)%11 by omega]

set_option exponentiation.threshold 100000 in
theorem interventionLane (h : Lane (run x 97120) v) (flip : Bool) :
    Lane (interventionRow x flip) (v ^^^ mask flip) := by
  intro j
  cases flip
  · simp [interventionRow,mask,h j]
  rw [interventionRow,if_pos rfl,Quiet.Beam.veto,h j,mask,if_pos rfl,
    Nat.testBit_xor,Nat.one_shiftLeft,Nat.testBit_two_pow]
  by_cases z : j=97122
  · subst j
    rw [if_pos (by decide),decide_eq_true (by decide)]
    simp
  rw [if_neg (by omega),decide_eq_false (by omega)]
  simp

theorem physical (h : Tidepool.Pool x) (l : Lane x v) (flip : Bool) :
    run (interventionRow x flip) 403371 6=result v flip := by
  have src : Lane (run x 0) v := l
  have g := working h
  have a := (src.blocksAt g (by decide) 8829).next g 0 (by decide)
  have w : Lane (run (interventionRow x flip) 0)
      (cycleBit (blocks v 8829) 0 ^^^ mask flip) := interventionLane a flip
  have c := continuous h flip
  have q := (w.ten c (by decide)).blocksAt c (by decide) 36669
  exact q.endBit c (by decide)

theorem checkNatural (b : Bool) :
    Tidepool.sample (data b) 500491=result (word b <<< 2) false := by
  have g := physical (Tidepool.pool _) (sourceLane b) false
  rwa [interventionRow,if_neg (by decide),←run_add] at g

theorem checkToggled (b : Bool) :
    Tidepool.edited (data b) 500491 97120 97128=result (word b <<< 2) true := by
  exact physical (Tidepool.pool _) (sourceLane b) true

end Rule30.Penta.Match.Tide
