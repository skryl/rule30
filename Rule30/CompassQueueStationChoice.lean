import Rule30.CompassQueueStationClock
import Rule30.CompassQueueAlarmCode

/-!
The one-rule program appends one on a one. The two input tapes
are zero except for a selected position. Address, capture time
and output time do not use the selected bit.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Station.Choice
open Pulse (Word)
open CTS (next halted initial)
open Ruler (frame)
open Watched.Control.Motion.Vault hiding frame initial

def q := panel repeatOne
def zeros (a : Nat) := List.replicate a false
def tape (a b : Nat) (v : Bool) := zeros a ++ v::zeros b
def slot (a b r : Nat) := 3*(a+b+1+r)
def k (a b r : Nat) := slot a b r+2
def d (a : Nat) := 3*a+1
def date (a b r : Nat) := target q (d a) (k a b r) - launch 0 (tape a b true)
def capture (a b r : Nat) := q.P*date a b r
def placed (a b r : Nat) (v : Bool) :=
  splice repeatOne (tape a b v) (q.tap (k a b r)) (capture a b r)

theorem length (a b : Nat) (v : Bool) : (tape a b v).length=a+b+1 := by
  simp [tape,zeros,Nat.add_assoc]

theorem stride (a b : Nat) :
    launch 0 (tape a b true)=launch 0 (tape a b false)+2^(d a) := by
  unfold tape
  rw [formula,formula,append,append,body,body,Nat.pow_zero,Nat.one_mul,Nat.one_mul,
    zeros,List.length_replicate,d,Nat.pow_succ,
    show 4+2*true.toNat+8*body (zeros b)=
      4+2*false.toNat+8*body (zeros b)+2 by simp;omega,Nat.mul_add]
  omega

theorem bound (a b r : Nat) (v : Bool) :
    launch 0 (tape a b v)≤2^(slot a b r) := by
  have h := (range 0 (tape a b v)).2
  rw [limit,length] at h
  exact Nat.le_trans h (Nat.pow_le_pow_right (by decide) (by unfold slot;omega))

theorem room (a b r : Nat) : d a≤k a b r := by unfold d k slot;omega

theorem before (a b r : Nat) :
    2^(k a b r)*2<date a b r ∧
    launch 0 (tape a b true)+date a b r=target q (d a) (k a b r) := by
  have h := bound a b r true
  have e : 2^(k a b r) = 2^(slot a b r)*4 := by rw [k,Nat.pow_add]
  have := Nat.two_pow_pos (slot a b r)
  rw [date,target]
  omega

theorem loaded (a b r : Nat) (v : Bool) :
    frame ((Queue.code repeatOne).row (tape a b v)) (capture a b r) (q.tap (k a b r))=(!v) := by
  obtain ⟨h,g⟩ := contrast q (room a b r)
  have e := (before a b r).2
  have u := stride a b
  rw [Queue.encoded,capture,install,Panel.deck]
  change frame (q.stream _) (q.P*_) _=_
  rw [q.offset]
  cases v with
  | false =>
    rw [show launch 0 (tape a b false)+date a b r=target q (d a) (k a b r)-2^(d a) by omega]
    exact g
  | true => rw [e];exact h

theorem period : q.P=64 := by rw [q,panel,Alarm.payload];rfl

theorem even (a b r : Nat) : capture a b r%2=0 := by rw [capture,period];omega

theorem sensor (a b r : Nat) (v : Bool) :
    Ray.Report (placed a b r v) (due (capture a b r)) (!v) := by
  have z := signal repeatOne (tape a b v) (q.tap (k a b r)) _ (even a b r)
  rw [loaded] at z
  exact z

theorem reads (a b r : Nat) (v : Bool) :
    run (placed a b r v) (capture a b r) (start (capture a b r)+↑(capture a b r))=(!v) := by
  let n := capture a b r
  have z := retained repeatOne (tape a b v) _ n n _ (Int.le_refl (q.tap (k a b r)))
  rw [Int.sub_add_cancel] at z
  exact z.trans (loaded ..)

theorem drains (a : Nat) :
    Halts next halted (initial repeatOne (zeros a)) := by
  induction a with
  | zero => exact ⟨0,rfl⟩
  | succ a ih =>
    obtain ⟨t,h⟩ := ih
    have e : next (initial repeatOne (zeros (a+1)))=initial repeatOne (zeros a) := by
      simp [zeros,List.replicate_succ,initial,next,repeatOne]
    exact ⟨t+1,by rwa [iterateSource,e]⟩

theorem source (a b : Nat) (v : Bool) :
    Halts next halted (initial repeatOne (tape a b v)) ↔ v=false := by
  cases v with
  | false =>
    have e : tape a b false=zeros (a+(b+1)) := by
      unfold tape zeros
      induction a with
      | zero => simp [List.replicate_succ]
      | succ a ih => rw [Nat.succ_add,List.replicate_succ,List.replicate_succ,List.cons_append,ih]
    rw [e]
    exact ⟨fun _ => rfl,fun _ => drains _⟩
  | true =>
    have h : true∈tape a b true := by simp [tape]
    exact ⟨fun e => False.elim (Alarm.nonempty h e),by intro e;contradiction⟩

theorem exact (a b r : Nat) (v : Bool) :
    Watched.alarm.eventually (placed a b r v) ↔
    Halts next halted (initial repeatOne (tape a b v)) := by
  rw [source,placed,observed _ _ _ _ (even a b r)]
  have h := reads a b r v
  rw [placed] at h
  rw [h]
  simp

end Rule30.Rotor.Front.Pair.Compass.Queue.Station.Choice
