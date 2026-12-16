import Rule30.TrackGatherSearch

/-! Keep the surrounding letters in the physical header. Calibrate
before selecting the one remaining input bit. -/
namespace Rule30.TrackGather
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock)
open Queue.Tower.Sentry.Canal hiding start
open DoubleRelay.Bobbin
open DoubleRelay.Bobbin.Track hiding address
open TrackBeacon (Word tip queue)
set_option Elab.async false
set_option maxRecDepth 5500
open TrackSync (Good payload table size index address pin start duration)

open TrackReturn (Batch floorTime jump depth)
open TrackSync (origin period message words)

open TrackReturn (bisect finds)
variable {h : Nat} (v : Batch h)

def rail := origin (v.word false)
def test (i : Nat) := (rail v).row (i*jump h) ((rail v).tap (pin h))
def offset := startAt (test v) (depth h) * jump h
def wait (h m : Nat) := jump h+floorTime h m

theorem series (i : Nat) : test v (i+2^depth h)=(!test v i) := by
  rw [test,test,Nat.add_mul,TrackReturn.span,(rail v).stride]
  simp

theorem longEnough (h : Nat) : 0<depth h := by
  have a := TrackSync.count h
  unfold size at a
  unfold depth pin address TrackReturn.bit
  have := Nat.two_pow_pos h
  omega

theorem ready :
    (rail v).row (offset v) ((rail v).tap (pin h))=false ∧
    (rail v).row (offset v+jump h) ((rail v).tap (pin h))=false ∧
    (rail v).row (offset v+jump h+jump h) ((rail v).tap (pin h))=true := by
  have z : test v 0=false := by
    rw [test,Nat.zero_mul,(rail v).zero]
    exact TrackSync.dark _ _ (by unfold pin;have := TrackSync.large h;omega)
  have p := triple (test v) (depth h) (longEnough h) z (series v)
  rw [offset,←Nat.succ_mul,←Nat.succ_mul]
  exact p

def setup := offset v+floorTime h 0-v.epoch false
def panel := Queue.Flare.Focus.age (rail v) (setup v)
def board (b : Bool) := Queue.Flare.Focus.age (panel v) (v.epoch b)

theorem dates :
    setup v+v.epoch false=offset v+floorTime h 0 ∧
    setup v+v.epoch true=offset v+jump h+floorTime h 0 := by
  have z := v.total false
  have a := TrackReturn.above false 0 h
  rw [v.step];unfold setup;omega

theorem repeatAt (i m : Nat) :
    (rail v).row (i+floorTime h m) ((rail v).tap (pin h))=
    (rail v).row i ((rail v).tap (pin h)) :=
  (rail v).periodic _ _ _ _ ((rail v).decrease _)

theorem initially (b : Bool) :
    (board v b).row 0 ((board v b).tap (pin h))=false := by
  rw [board,panel,Queue.Flare.Focus.aged,Queue.Flare.Focus.aged,Queue.Flare.Focus.location,
    Queue.Flare.Focus.location,Nat.add_zero]
  cases b
  · rw [(dates v).1,repeatAt];exact (ready v).1
  rw [(dates v).2,repeatAt];exact (ready v).2.1

theorem repeatAfter (b : Bool) (m : Nat) :
    (board v b).row (wait h m) ((board v b).tap (pin h))=b := by
  rw [board,panel,Queue.Flare.Focus.aged,Queue.Flare.Focus.aged,Queue.Flare.Focus.location,
    Queue.Flare.Focus.location,←Nat.add_assoc,wait,←Nat.add_assoc,repeatAt]
  cases b
  · rw [(dates v).1,Nat.add_right_comm,repeatAt];exact (ready v).2.1
  rw [(dates v).2,Nat.add_right_comm,repeatAt];exact (ready v).2.2

end Rule30.TrackGather
