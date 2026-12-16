import Rule30.DoubleRelayBobbinTrackRetryMark

/-! A restart that never tests the alarm. Wait for the first band
clearance through the next address, then use the old head signal to
select an extension. Empty, low, and high inputs clear respectively
after seven, three, and one address periods. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Retry
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass
set_option Elab.async false

def wait (j : Nat) : Word → Nat
  | [] => 2^j*7
  | b::_ => Queue.skip j b

variable (j : Nat) (w : Word)

theorem wait_pos : 0<wait j w := by
  cases w
  · exact Nat.mul_pos (Nat.two_pow_pos _) (by decide)
  exact Queue.positive ..

theorem wait_le : wait j w≤2^(j+3) := by
  rw [Nat.pow_add,show (2:Nat)^3=8 by rfl]
  cases w with
  | nil => exact Nat.mul_le_mul_left _ (by decide)
  | cons b w =>
    cases b <;> simp [wait,Queue.skip,Nat.pow_succ] <;> omega

theorem crossed :
    Queue.launch j w+wait j w=Queue.launch (j+3) w.tail := by
  cases w with
  | nil =>
    rw [wait,List.tail_nil,Queue.vacant,Queue.vacant,Nat.pow_add,show (2:Nat)^3=8 by rfl]
    omega
  | cons b w => exact Queue.pop ..

theorem next_deck (q : Queue.Panel) :
    q.after (q.deck j w) (wait j w)=q.deck (j+3) w.tail := by
  rw [Queue.Panel.deck,q.clock,crossed]
  rfl

theorem clearance (q : Queue.Panel) :
    q.First (q.deck j w) (q.clear (j+3)) (wait j w) := by
  refine ⟨wait_pos ..,?_,?_⟩
  · rw [next_deck]
    exact (q.touched ..).1
  intro u _ lu
  rw [Queue.Panel.deck,q.clock,Bool.eq_false_iff,Ne,q.reset]
  intro early
  have latest := Queue.aligned (j+3) w.tail
  rw [←crossed,show Queue.launch j w+wait j w=
    Queue.launch j w+u+(wait j w-u) by omega] at latest
  have b := Nat.le_of_dvd (by omega : 0<wait j w-u)
    ((Nat.dvd_add_iff_right early).mpr latest)
  have g := wait_le j w
  omega

def head (w : Word) := w.head?.getD false

def patch (p : CTS.Program) (j : Nat) (w : Word) := Queue.production p j (head w)

def nextTape (p : CTS.Program) (j : Nat) (w : Word) := w.tail++patch p j w

def duration (p : CTS.Program) (j : Nat) (w : Word) :=
  wait j w+2^(Queue.limit (j+3) w.tail)*Queue.body (patch p j w)

def gate (size d j : Nat) (x : Row) :=
  let q := Queue.board d x
  if q.after x (2^j) (q.tap (j+1)) then 0 else Queue.read size d x j

def check (size d j : Nat) (x : Row) (u : Nat) :=
  let q := Queue.board d x
  Queue.someUpTo u fun a =>
    q.firstAt x (q.clear (j+3)) a && q.extendAt (q.after x a) (gate size d j x) (u-a)

variable (p : CTS.Program)

theorem gated :
    gate p.size (Queue.data p).length j (Queue.install p j w)=
      Queue.signals (patch p j w) := by
  rw [gate,(Queue.hardware ..).1,(Queue.hardware ..).2,Queue.install]
  have g := Contact.ray (Queue.panel p) j w
  cases e : (Queue.panel p).after ((Queue.panel p).deck j w) (2^j)
      ((Queue.panel p).tap (j+1)) <;>
    rw [e] at g <;>
    cases w with
    | nil => simp_all [patch,head,Queue.production,Queue.signals,Queue.body]
    | cons b w => cases b <;> simp_all [patch,head,Queue.production,Queue.signals,Queue.body]

theorem checked (u : Nat) :
    check p.size (Queue.data p).length j (Queue.install p j w) u=true ↔ u=duration p j w := by
  simp only [check,Queue.anyBound,(Queue.hardware ..).1,Bool.and_eq_true,
    Queue.Panel.probe,gated]
  simp only [Queue.install]
  constructor
  · rintro ⟨a,l,f,g⟩
    have h := (Queue.panel p).firstUnique f (clearance j w _)
    subst a
    rw [next_deck,Queue.Panel.confirmed,Queue.Panel.exactExtension] at g
    rw [duration,←g,Nat.add_sub_of_le l]
  intro e
  subst u
  refine ⟨wait j w,Nat.le_add_right _ _,clearance ..,?_⟩
  rw [duration,Nat.add_sub_cancel_left,next_deck,Queue.Panel.confirmed,
    Queue.Panel.exactExtension]

theorem duration_pos : 0<duration p j w :=
  Nat.lt_of_lt_of_le (wait_pos j w) (Nat.le_add_right _ _)

theorem interval : Queue.launch j w+duration p j w=
    Queue.launch (j+3) (nextTape p j w) := by
  rw [duration,←Nat.add_assoc,crossed,nextTape,Queue.added,Nat.add_comm]

theorem arrived :
    (Queue.panel p).after (Queue.install p j w) (duration p j w)=
      Queue.install p (j+3) (nextTape p j w) := by
  rw [Queue.install,Queue.Panel.deck,Queue.Panel.clock,interval]
  rfl

end Rule30.DoubleRelay.Bobbin.Track.Retry
