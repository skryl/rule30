import Rule30.DoubleRelayBobbinTrackRetryDrive
import Rule30.DoubleRelayBobbinTrackRetryParity

/-! A moving command path for the unmodified Queue encoding. Only
a high head invokes a program lookup and an extension comparison.
For a low or an empty head the two retained samples determine the
whole command duration. The schedule of lost and delayed samples is
arbitrary and is not an input to the encoding. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Retry
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass
set_option Elab.async false

structure Schedule where
  lost : Nat → Channel
  round : Nat → Channel → Nat

def choose (s : Schedule) (d n : Nat) (x : Row) :=
  receive (Queue.board d x) (3*n) x (s.lost n) (s.round n)

def allowed (s : Schedule) (size d n : Nat) (x : Row) (u : Nat) :=
  let q := Queue.board d x
  let j := 3*n
  match choose s d n x with
  | none => decide (u=2^j*7)
  | some false => decide (u=Queue.skip j false)
  | some true => decide (2^j≤u) &&
      q.extendAt (q.after x (2^j)) (Queue.read size d x j) (u-2^j)

inductive Route (s : Schedule) (size d : Nat) (x : Row) : Nat → Nat → Prop where
  | start : Route s size d x 0 0
  | next {n t u} : Route s size d x n t → allowed s size d n (Ruler.frame x t) u=true →
      Route s size d x (n+1) (t+Queue.ticks d (Ruler.frame x t) u)

def tape (p : CTS.Program) (w : Word) (n : Nat) :=
  (iterateSource CTS.next (CTS.initial p w) n).tape

def elapsed (p : CTS.Program) (w : Word) : Nat → Nat
  | 0 => 0
  | n+1 => elapsed p w n+(Queue.panel p).P*duration p (3*n) (tape p w n)

variable (s : Schedule) (p : CTS.Program) (w : Word) (n : Nat)

theorem chooses :
    choose s (Queue.data p).length n (Queue.install p (3*n) w)=w.head? := by
  rw [choose,(Queue.hardware ..).1,Queue.install,received]

theorem permits (u : Nat) :
    allowed s p.size (Queue.data p).length n (Queue.install p (3*n) w) u=true ↔
    u=duration p (3*n) w := by
  rw [allowed,chooses,(Queue.hardware ..).1]
  cases w with
  | nil => simp [duration,wait,patch,head,Queue.production,Queue.body]
  | cons b w =>
    cases b
    · simp [duration,wait,patch,head,Queue.production,Queue.body]
    rw [(Queue.hardware ..).2,Queue.install]
    simp only [List.head?_cons,Bool.and_eq_true,decide_eq_true_eq]
    rw [show (Queue.panel p).after ((Queue.panel p).deck (3*n) (true::w)) (2^(3*n))=
        (Queue.panel p).deck (3*n+3) w from (Queue.panel p).advance _ true _,
      Queue.Panel.confirmed,Queue.Panel.exactExtension]
    simp only [duration,wait,patch,head,Queue.production,List.head?_cons,List.tail_cons,
      Option.getD,if_true,Queue.skip]
    omega

theorem tape_next :
    tape p w (n+1)=nextTape p (3*n) (tape p w n) := by
  let c := iterateSource CTS.next (CTS.initial p w) n
  rw [tape,iter_next]
  change (CTS.next c).tape=nextTape p (3*n) c.tape
  cases e : c.tape with
  | nil => simp [CTS.next,e,nextTape,patch,head,Queue.production]
  | cons b y =>
    obtain ⟨t,o⟩ := Contact.opens (p:=p) (w:=w) (n:=n)
      (by change c.tape≠[];rw [e];simp)
    have a : c.phase=Queue.phase p (3*n) := o.full.1
    cases b <;> simp [CTS.next,e,a,nextTape,patch,head,Queue.production]

local notation "X" => Encoding.row (Queue.code p) w
local notation "D" => List.length (Queue.data p)
local notation "Q" => Queue.panel p

theorem arrival :
    Ruler.frame X (elapsed p w n)=Queue.install p (3*n) (tape p w n) := by
  induction n with
  | zero =>
    rw [elapsed,Ruler.origin,Queue.encoded,Nat.mul_zero]
    rfl
  | succ n ih =>
    rw [elapsed,Ruler.add,ih,Nat.mul_succ,tape_next]
    exact arrived ..

theorem timing :
    n≤elapsed p w n ∧ elapsed p w n+(Q).P*Queue.launch 0 w=
      (Q).P*Queue.launch (3*n) (tape p w n) := by
  induction n with
  | zero =>
    rw [elapsed,Nat.mul_zero,Nat.zero_add]
    exact ⟨Nat.le_refl _,rfl⟩
  | succ n ih =>
    rw [elapsed,Nat.mul_succ,tape_next,←interval,Nat.mul_add]
    exact ⟨Nat.add_le_add ih.1 (Nat.mul_pos (Queue.fixedClock (Queue.ready p w)).2
      (duration_pos ..)),by rw [Nat.add_right_comm,ih.2]⟩

theorem route (t : Nat) :
    Route s p.size D X n t ↔ t=elapsed p w n := by
  constructor
  · intro h
    induction h with
    | start => rfl
    | @next n t u a g ih =>
      rw [ih,arrival,permits] at g
      rw [ih,g,elapsed,arrival,Queue.ticks,(Queue.hardware ..).1]
  rintro rfl
  induction n with
  | zero => exact .start
  | succ n ih =>
    have g : allowed s p.size D n (Ruler.frame X (elapsed p w n))
        (duration p (3*n) (tape p w n))=true := by rw [arrival,permits]
    have h := Route.next ih g
    rw [Queue.ticks,arrival,(Queue.hardware ..).1] at h
    exact h

end Rule30.DoubleRelay.Bobbin.Track.Retry
