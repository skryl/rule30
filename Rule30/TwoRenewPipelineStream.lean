import Rule30.TwoRenewPipelineBridge
import Rule30.TwoFiveDevicePeriod

/-!
A stream of independently specified operands and three-way branch
tables. The written words, zero flag and next sign have fixed
geometric addresses determined only by the operand widths.
-/
namespace Rule30.Two.Renewal.Pipeline
open Binary (Operand outcome)
open Feedback.Five Feedback Recurrent
open Control hiding Word

structure Job where
  arg : Operand
  policy : Policy
deriving DecidableEq, Repr

def Job.block (j : Job) := (issue j.arg.low j.arg.high).seq (bridge j.policy)

def Job.answer (j : Job) (c : Bool) := Binary.result j.arg.num c

def Job.next (j : Job) (c : Bool) :=
  choose j.policy (c && decide (j.arg.num=0)) (decide (j.answer c=0))

def Job.view (j : Job) (x : Row) := watch x j.arg.high.length

theorem Job.cost (j : Job) : j.block.cost=14+8*j.arg.high.length := by
  rw [block,Device.cost_seq,duration,show (bridge j.policy).cost=2 by rfl]
  omega

def stream (f : Nat → Job) : Device.Stream where
  op i := (f i).block
  progress i := by rw [Job.cost];omega

def Ready (f : Nat → Job) (i : Nat) (x : Row) (c : Bool) :=
  (stream f).Ready i x (sign c)

def restTape (f : Nat → Job) (i : Nat) :=
  Dense.load (bridge (f i).policy).tape ((stream f).tape (i+1))

structure Correct (j : Job) (v : View) (c : Bool) : Prop where
  value : v.amount=j.answer c
  zero : v.zero=decide (v.amount=0)
  residual : v.residual=v.amount-1
  underflow : v.post 2=(c && decide (j.arg.num=0))
  select : follow j.policy v=j.next c

variable {f : Nat → Job} {i : Nat} {x : Row} {c : Bool}

theorem Ready.active (h : Ready f i x c) :
    Active x (restTape f i) (f i).arg.low (f i).arg.high c := by
  have r : (f i).block.Live x ((stream f).tape (i+1)) (sign c) := Device.Stream.Ready.live h
  exact (Device.Live.split (d:=issue (f i).arg.low (f i).arg.high)
    (e:=bridge (f i).policy) r).1

theorem Ready.data (h : Ready f i x c) :
    ((f i).view x).Live (restTape f i) (outcome (f i).arg.low (f i).arg.high c) :=
  h.active.read.2.2

theorem Ready.correct (h : Ready f i x c) : Correct (f i) ((f i).view x) c := by
  have a : ((f i).view x).amount=(f i).answer c := h.active.value
  have u : ((f i).view x).post 2=(c && decide ((f i).arg.num=0)) :=
    h.data.underflow.trans (final_pins _ _ _).2
  obtain ⟨b,d⟩ := h.data.correct
  exact ⟨a,b,d,u,by rw [follow,u,b,a,Job.next]⟩

theorem Ready.relay (h : Ready f i x c) :
    Ready f (i+1) (frame ((f i).view x).post 2) (follow (f i).policy ((f i).view x)) :=
  View.Live.relay (k:=(f i).policy) h.data

theorem Job.exit (j : Job) (x : Row) : frame x j.block.cost=frame (j.view x).post 2 := by
  dsimp only [view,watch]
  rw [block,Device.cost_seq,duration,show (bridge j.policy).cost=2 by rfl,
    frame_add,frame_add]

theorem Ready.next (h : Ready f i x c) :
    Ready f (i+1) (frame x (f i).block.cost) ((f i).next c) := by
  rw [Job.exit,←h.correct.select]
  exact h.relay

def phase (f : Nat → Job) (c : Bool) : Nat → Bool
  | 0 => c
  | i+1 => (f i).next (phase f c i)

theorem execute (f : Nat → Job) (c : Bool) (i : Nat) :
    Ready f i (frame ((stream f).input (sign c)) ((stream f).clock i)) (phase f c i) := by
  induction i with
  | zero => rw [Device.Stream.clock,frame_zero];exact (stream f).start (sign c)
  | succ i ih => rw [Device.Stream.clock,frame_add,phase];exact ih.next

def Repeats (f : Nat → Job) (n r : Nat) :=
  0<r ∧ ∀ i, n≤i → f (i+r)=f i

def seed (w : List Bool) := sign (w.head?.getD false)

def install (f : Nat → Job) (n r : Nat) := (stream f).compile n r seed

theorem compiled {n r : Nat} (h : Repeats f n r) (c : Bool) (i : Nat) :
    Ready f i (frame ((install f n r).row [c]) ((stream f).clock i)) (phase f c i) := by
  have a : (stream f).Repeats n r := by
    refine ⟨h.1,fun j l => ?_⟩
    change (f (j+r)).block.tape=(f j).block.tape
    rw [h.2 j l]
  rw [install,a.built]
  exact execute _ _ _

theorem budget (f : Nat → Job) (n r : Nat) (w : List Bool) :
    let a := install f n r
    let m := (stream f).clock (n+r)
    (a.data w).length+a.left.bits.length≤19*m+8+2^(26*m) :=
  (stream f).budget n r seed w

end Rule30.Two.Renewal.Pipeline
