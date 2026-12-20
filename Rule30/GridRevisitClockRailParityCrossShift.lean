import Rule30.GridRevisitClockRailParityCross

/-!
A joint interface for time shifts in either of the two paths.
One train recurs in the inverse trace at the current reference.
The forward train begins after the next 15 ticks. A shift back
keeps that gap and moves a known word between the two trains.
-/
namespace Rule30.Grid.Revisit.ClockRail.Parity.Cross
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Race Growth
open Shadow.Control
open Counter (Window)
open Guard.Stable (segment)
set_option maxHeartbeats 4400000
set_option maxRecDepth 7000
set_option Elab.async false
open Opposed (Joint)

structure End where
  clock : Trace
  rear : Trace
  front : Trace
  delay : Nat

structure Holds (x : Tape) (n : Nat) (e : End) (i j : Nat) : Prop where
  rear : At x n (train e.clock e.rear j)
  clock : At (steps x 15) n e.clock
  front : Primed (steps x 15) n e.clock (15*i+e.delay) e.front

def origin (d : Nat) : End := ⟨pulse,Turn.endMark,Turn.lead false,d⟩

variable {x : Tape} {n i j : Nat} {p q : End}

theorem enter (h : Joint x n (i+1) j false) : Holds x n (origin 0) i j :=
  ⟨h.rear,Renew.prefixTrain (r:=1) h.ahead (by omega),Opposed.advance (by omega) h⟩

theorem exit {k : Nat} (h : Holds x n (origin (15*k)) i j) :
    Joint x n (i+k+1) j false := by
  have z : Primed (steps x 15) n pulse (15*i+15*k) (Turn.lead false) := h.front
  rw [←Nat.mul_add] at z
  have m : steps x (15*(i+k+1))=steps (steps x 15) (15*(i+k)) := by
    rw [←steps_add,Nat.mul_add,Nat.mul_one,Nat.add_comm]
  refine ⟨h.rear,⟨?_,?_⟩,?_⟩
  · rw [m,show 15*(i+k+1)=15*(i+k)+15 by omega,Profile.join,reverse_cancel,
      (AndWave.exactFront z).1,append_train pulse (i+k) 1]
    have a : trace (steps x 15) n 15=pulse := h.clock
    rw [a];rfl
  · rw [m]
    exact (AndWave.exactFront z).2
  rw [m];exact z.mark

structure PathCheck (p q : End) (bits width gain : Nat) : Prop where
  steady : Steady p.clock q.clock bits width
  earlier : ∀ {x : Tape} {n j : Nat}, At x n (train p.clock p.rear j) →
    Window x n width bits.testBit → At x (n+width) (train q.clock q.rear (j+gain))
  later : ∀ {x : Tape} {n i : Nat}, 2≤n →
    Primed x n p.clock (15*i+p.delay) p.front → Window x n width bits.testBit →
    Primed x (n+width) q.clock (15*i+q.delay) q.front

theorem via {bits width gain : Nat} (test : PathCheck p q bits width gain)
    (hn : 2≤n) (h : Holds x n p i j) (w : Window x n width bits.testBit) :
    Holds x (n+width) q i (j+gain) := by
  have c := h.clock
  have t : trace (steps x 15) n 15=p.clock := by
    unfold At at c
    rw [h.front.length] at c
    exact c
  have a : Window (steps x 15) n width bits.testBit := by
    intro r l
    change drop (steps x 15) n r=_
    rw [Repeat.before,t,Counter.fillLocalMany (x:=drop x n) (y:=bits.testBit) w _ r l]
    exact test.steady.2 ⟨r,l⟩
  exact ⟨test.earlier h.rear w,test.steady.sweep a c,test.later hn h.front a⟩

structure Alignment (p q : End) (s : Trace) (gain : Nat) : Prop where
  marker : p.front=q.front
  length : q.clock.length=15
  rotate : p.clock++s=s++q.clock
  earlier : train p.clock p.rear gain=s++q.rear
  later : Twin.past p.clock p.delay ++ s=Twin.past q.clock q.delay
  time : p.delay + s.length=q.delay

variable {s : Trace} {gain : Nat}

theorem Alignment.rear (a : Alignment p q s gain) (j : Nat) :
    train p.clock p.rear (j+gain)=s++train q.clock q.rear j := by
  induction j with
  | zero => rw [Nat.zero_add]; exact a.earlier
  | succ j ih =>
    rw [Nat.succ_add,Twin.train,ih,←List.append_assoc,a.rotate,List.append_assoc]
    rfl

theorem Alignment.front (a : Alignment p q s gain) (i : Nat) :
    Twin.past p.clock (15*i+p.delay)++s=Twin.past q.clock (15*i+q.delay) := by
  have r (m : Nat) : train p.clock [] m ++ s=s++train q.clock [] m := by
    induction m with
    | zero => simp [Twin.train]
    | succ m ih =>
      rw [Twin.train,List.append_assoc,ih,←List.append_assoc,a.rotate,List.append_assoc]
      rfl
  rw [past_more,past_more q.clock,show 15*i%15=0 by omega,
    show 15*i/15=i by omega,Nat.zero_add,Nat.zero_add,List.append_assoc,
    r,←List.append_assoc,a.later]

theorem earlier (a : Alignment p q s gain) (h : Holds (steps x s.length) n p i (j+gain)) :
    Holds x n q i j := by
  have z := h.rear
  rw [a.rear] at z
  obtain ⟨g,v⟩ := At.take (a:=s) (b:=train q.clock q.rear j) z
  rw [reverse_cancel] at v
  have y : At (steps (steps x s.length) 15) n (p.clock++s) := by
    refine At.extend h.clock ?_
    rw [h.front.length,reverse_cancel];exact g
  rw [a.rotate,←steps_add,Nat.add_comm,steps_add] at y
  obtain ⟨w,l⟩ := At.take (a:=s) (b:=q.clock) y
  rw [reverse_cancel] at l
  have u := h.front
  have m : steps (steps x 15) (15*i+q.delay) =
      steps (steps (steps x s.length) 15) (15*i+p.delay) := by
    rw [←steps_add,←steps_add,←steps_add,←a.time]
    apply congrArg (steps x);omega
  refine ⟨v,l,⟨a.length,?_,?_,?_⟩⟩
  · have r := l
    rw [←List.take_append_drop 4 q.clock] at r
    have f := (At.take (a:=q.clock.take 4) (b:=q.clock.drop 4) r).1
    unfold At at f
    rw [List.length_take,a.length] at f
    exact f
  · rw [m,←a.front,show 15*i+q.delay=15*i+p.delay+s.length by rw [←a.time,Nat.add_assoc],
      Profile.join,u.train,reverse_cancel]
    rw [←steps_add,Nat.add_comm s.length,steps_add]
    exact congrArg (fun y => _ ++ y) w
  rw [m,←a.marker];exact u.mark

end Rule30.Grid.Revisit.ClockRail.Parity.Cross
