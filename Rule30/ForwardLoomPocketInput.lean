import Rule30.ForwardLoomPocketSeed

/-! Calibration and input-dependent contact. Only the first bit
sets a date. Both bits enter through the ordinary Queue launch. -/
namespace Rule30.ForwardLoom.Spark.Pocket
open Rotor.Front.Pair.Compass.Queue
open Rotor.Front.Pair.Compass.Queue.Flare
open Fast (Clock Top)
open Rotor.Front.Pair.Compass.Pulse (Word)
open Watched.Control.Motion.Vault.Ray (walk)
open Two.Feedback.Five.Watch
open SparseTag.Tide hiding walk
open Column.Heartbeat (pulse lost breaks)
set_option maxRecDepth 8000
set_option maxHeartbeats 20000000

private theorem forward {x : Row} {a : Int} {u v : Nat} (n : Nat)
    (h : Top x a u) (e : fast u n=v) : Top (Ruler.frame x n) a v := by
  rw [←e,←compute]
  exact h.run n

private theorem beforeShift : Top (seed.row 2048) (-35) 0xa600000001 := by
  have eq : fast 0xa600000000 (8*2048)=0xa600000001 := by decide +kernel
  rw [Fast.Clock.row,show seed.P=8 by rfl]
  exact forward (8*2048) top eq

theorem resetX (c : Clock) (n : Nat) : (reset c n).x=c.row n := rfl

theorem high : Top medium.x (-35) 0xa66a1dfa62 := by
  have eq : fast 0xa600000001 (8*1190)=0xa66a1dfa62 := by decide +kernel
  rw [medium,resetX,show 3238=2048+1190 by decide,seed.add,show seed.P=8 by rfl]
  exact forward (8*1190) beforeShift eq

def read (i n : Nat) : Bool :=
  (fast (0xa66a1dfa62 >>> offset i) (8*n)).testBit 0

theorem atTime (i n : Nat) (h : i≤3) :
    medium.row n (tap medium i)=read i n := by
  rw [location _ h,read,←compute]
  have k := (high.higher (offset i)).run (8*n) 0
  rw [Int.natCast_zero,Int.add_zero] at k
  exact k

private theorem tests : ∀i : Fin 4,
    read i.val (launch (3*i.val) [])=true ∧
    read i.val (launch (3*i.val) []+unit i.val)=true := by
  decide +kernel

theorem singleton (i : Nat) (h : i≤3) (b : Bool) :
    medium.row (launch (3*i) [b]) (tap medium i)=false := by
  have e : Spark.bit medium i (launch (3*i) [])=true :=
    (atTime i _ h).trans (tests ⟨i,by omega⟩).1
  have g : Spark.bit medium i (launch (3*i) []+unit i)=true :=
    (atTime i _ h).trans (tests ⟨i,by omega⟩).2
  change Spark.bit medium i (launch (3*i) [b])=false
  cases b
  · rw [(dates i).2,quarter,e];rfl
  rw [(dates i).1,(dates i).2,Nat.add_right_comm,quarter,g];rfl

theorem prepared (i : Nat) (h : i≤3) : Ready empty medium i := by
  have r := tests ⟨i,by omega⟩
  intro v
  cases v with
  | nil => exact (atTime i _ h).trans r.1
  | cons b v =>
    rw [Glass.apart]
    have p : medium.tap (3*i+4)<tap medium i := medium.decreasing (by unfold rank;omega)
    rw [medium.periodic _ _ _ _ p]
    exact singleton i h b

private theorem checkInput : ∀a b : Bool,
    read (stop a) (launch 0 [a,b]+amount a)=(!b) := by
  decide +kernel

theorem answer (a b : Bool) :
    medium.row (launch 0 [a,b]+amount a) (tap medium (stop a))=(!b) :=
  (atTime _ _ (by cases a <;> decide)).trans (checkInput a b)

end Rule30.ForwardLoom.Spark.Pocket
