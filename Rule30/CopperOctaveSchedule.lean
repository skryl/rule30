import Rule30.CopperOctaveAge

/-! Bisect one reference trace per width, independent of all tape contents. Subtract the initial age of the zero branch. The same clock and delay serve both choices of the selected symbol. -/
namespace Rule30.Copper.Octave
open DoubleRelay.Bobbin
open Rotor.Front.Pair.Compass
open Queue.Binary (age body parse elapsed Move)
open Queue.Fast (Clock shape)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Tower.Sentry.Canal hiding extra
open Pulse (Word)
open Ruler (frame)
open Track.Latch.Pair (payload)
open GuardFork (Socket)
open Chant (program)
open Track.Latch.Silence (front_pick selected_at)
open Track (Triple High)
open Track.Latch (Emitter)
set_option Elab.async false
set_option maxRecDepth 4096

def host (h m : Nat) : Socket := ⟨p,K h,m,0⟩
def traceOf (h i : Nat) :=
  let q := host h 0
  q.clock.row (q.bias+i) q.ray
def depth (h : Nat) := K h+1-rank h
def baseAge (h : Nat) := span h*begin false
def epoch (h : Nat) :=
  Unison.bisect (traceOf h) (gap h) (depth h) (baseAge h)

variable (h : Nat)

theorem invariant (m : Nat) (u : Word) (t : Nat) :
    Unison.measure (host h m) u t=traceOf h (age 0 u+t) := by
  unfold Unison.measure Socket.entry Socket.ray Socket.bias
  rw [show (host h m).clock=(host h 0).clock from rfl,
    show (host h m).command=(host h 0).command from rfl,Nat.add_assoc]
  rfl

theorem stride : gap h*2^depth h=2^(K h+1) := by
  unfold gap depth
  have a : rank h≤K h+1 := by have := room h;unfold rank;omega
  rw [←Nat.pow_add,Nat.add_sub_of_le a]

theorem startLow : traceOf h (baseAge h)=false := by
  let z : Fill h := fun _ _ => false
  obtain ⟨w,e⟩ := List.head?_eq_some_iff.mp (writer z false).2.1
  have y := aligned z false
  rw [e] at y
  have g := Unison.sign (host h 0) (tape z false) (first z false) y
  rw [invariant] at g
  have x : age 0 (tape z false)+first z false=baseAge h := by
    have l := narrow z false
    rw [first,Nat.add_sub_of_le]
    · rfl
    exact Nat.le_trans (Nat.le_of_lt l) (Nat.le_mul_of_pos_right _ (by decide))
  rw [x] at g
  exact g

theorem place :
    baseAge h≤epoch h ∧ epoch h+gap h≤baseAge h+2^(K h+1) ∧
      traceOf h (epoch h)=false ∧ traceOf h (epoch h+gap h)=true := by
  let q := host h 0
  have a : traceOf h (baseAge h+gap h*2^depth h)=true := by
    rw [stride]
    have t := (q.clock.front (q.bias+baseAge h) (K h+1)).1
    change q.clock.row (q.bias+(baseAge h+2^(K h+1))) (q.clock.tap (K h+1))=true
    have g : q.clock.row (q.bias+baseAge h) (q.clock.tap (K h+1))=false := startLow h
    rw [←Nat.add_assoc,Bool.eq_not_of_ne t,g]
    rfl
  have e := Unison.splitRise _ (gap h) (depth h) _ (startLow h) a
  rw [stride] at e
  exact e

variable {h} (z : Fill h)
def delay := epoch h-age 0 (tape z false)
def rig := host h (delay z)
def row (b : Bool) := (rig z).encoding.row (tape z b)

theorem duration : (rig z).elapsed=delay z :=
  Unison.resetTime (host h 0) (delay z)

theorem effective : age 0 (tape z false)+delay z=epoch h := by
  have g : span h≤baseAge h := Nat.le_mul_of_pos_right _ (by decide)
  exact Nat.add_sub_of_le (Nat.le_trans (Nat.le_of_lt (narrow z false))
    (Nat.le_trans g (place h).1))

theorem calibrated (b : Bool) :
    Unison.measure (rig z) (tape z b) (rig z).elapsed=b := by
  rw [duration,rig,invariant]
  cases b
  · rw [effective]
    exact (place h).2.2.1
  rw [shift,Nat.add_right_comm,effective]
  exact (place h).2.2.2

end Rule30.Copper.Octave
