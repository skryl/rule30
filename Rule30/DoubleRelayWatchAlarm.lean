import Rule30.DoubleRelayWatch

/-!
A fixed layout accepts every countdown up to its capacity and either
initial control bit. All arrivals share one actuator, X bank format,
receiver and stationary detector. The bound only fixes the size of
the quiet margins.
-/
namespace Rule30.Two.Feedback.Five.Watch.Layout
open Recurrent

variable (c : Layout) (a : Nat) (q : Bool)

def core : Row := fun j => c.raw a q c.limit
  (j-(Receiver.site c.endTime+9*↑c.width-↑(c.ticks c.limit)))

def date (n : Nat) :=
  c.ticks n+13*(c.width+5+device.turns+c.delay)+4

theorem parts : Receiver.chunks c.endTime=c.cost+c.width ∧
    Receiver.slack c.endTime=0 ∧ c.rounds=c.cost+c.width+5 := by
  unfold rounds Receiver.rounds Receiver.slack Receiver.chunks endTime
  omega

theorem shifted : Receiver.board c.endTime device (c.core a q)=c.board a q c.limit := by
  funext j
  change c.core a q (j-6*↑c.size)=c.raw a q c.limit (j-c.head c.limit)
  rw [core]
  congr 1
  rw [Receiver.site,c.parts.1,c.parts.2.1,head,station,size,Handoff.span,c.parts.2.2,c.total]
  omega

theorem timed : Receiver.date c.endTime device=c.date c.limit := by
  change 13*c.size+4=_
  rw [date,size,Handoff.span,c.parts.2.2,c.total]
  omega

theorem landing : Receiver.focus c.endTime (run (c.core a q) c.endTime)=
    OutPort.front (c.packet a q) c.width := by
  funext j
  rw [Receiver.focus,OutPort.front,c.stop,run_add]
  have e : run (c.core a q) (c.ticks c.limit)=
      fun j => c.packet a q (j-(Receiver.site c.endTime+9*↑c.width)) := by
    funext i
    unfold core
    rw [translate]
    have s := congrFun (c.restore a q c.limit) (i-(Receiver.site c.endTime+9*↑c.width))
    rw [Ruler.frame] at s
    rw [← s];congr 1;omega
  rw [e,translate,← c.stop]
  congr 1;omega

variable {a} (h : a<2^c.width)
include h

theorem ready : Receiver.Ready (run (c.core a q) c.endTime) c.endTime device ∧
    run (c.core a q) c.endTime (Receiver.site c.endTime)=(q && decide (a=0)) := by
  obtain ⟨base,u,_⟩ := OutPort.terminal (c.armed a q) h
  rw [gate] at u
  refine ⟨?_,?_⟩
  · unfold Receiver.Ready
    rw [landing]
    exact base
  have v := congrFun (c.landing a q) 0
  rw [Receiver.focus,Int.zero_add] at v
  exact v.trans u

theorem full (t : Nat) :
    detector.fires (run (c.board a q c.limit) t) ↔ t=c.date c.limit ∧ q=true ∧ a=0 := by
  have r := Receiver.pulse (c.ready q h).1 t
  have e (b : Bool) : device.action (Receiver.result b)=0 ↔ b=true := by cases b <;> decide +kernel
  rwa [shifted,timed,e,(c.ready q h).2,Bool.and_eq_true,decide_eq_true_eq] at r

theorem pulse (n : Nat) (u : n≤c.capacity) (t : Nat) :
    detector.fires (run (c.board a q n) t) ↔ t=c.date n ∧ q=true ∧ a=0 := by
  have b := Nat.le_trans u c.covers
  have p := c.full q h (c.ticks (c.limit-n)+t)
  have e : c.ticks c.limit=c.ticks (c.limit-n)+c.ticks n := by
    simpa [Nat.sub_add_cancel b] using c.sum (c.limit-n) n
  rw [run_add,c.approach a q _ _ (by omega),show c.limit-(c.limit-n)=n by omega] at p
  rw [p]
  exact and_congr (by unfold date;omega) Iff.rfl

theorem sounds (n : Nat) (u : n≤c.capacity) :
    detector.eventually (c.board a q n) ↔ q=true ∧ a=0 := by
  simp [Detector.eventually,c.pulse q h n u]

end Rule30.Two.Feedback.Five.Watch.Layout
