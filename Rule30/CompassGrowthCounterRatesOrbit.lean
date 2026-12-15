import Rule30.CompassGrowthCounterRatesProbe

/-!
An indefinitely repeating two-counter program. Read a sender and
deposit one or three units on the other side. At zero exchange
directions and select the opposite rate. Every operation is an
individual INC or DECJZ instruction.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Beacon

inductive Pay where
  | test | one | two | three
  deriving DecidableEq, Repr

def Pay.due : Pay → Nat
  | .test => 0
  | .one => 1
  | .two => 2
  | .three => 3

def Pay.after : Pay → Pay
  | .test | .one => .test
  | .two => .one
  | .three => .two

def earn (b : Bool) := if b then Pay.three else .one

structure Control where
  back : Bool
  fast : Bool
  pay : Pay
  deriving DecidableEq, Repr

def table (q : Control) : Two.Instr Control :=
  if q.pay=.test then
    let normal := {q with pay := earn q.fast}
    let other := Control.mk (!q.back) (!q.fast) .test
    if q.back then .decY normal other else .decX normal other
  else
    let later := {q with pay := q.pay.after}
    if q.back then .incX later else .incY later

structure Task extends Control where
  sender : Nat
  receiver : Nat
  deriving DecidableEq, Repr

namespace Task
variable (s : Task)

def report : Two.Config Control :=
  if s.back then ⟨s.toControl,s.receiver,s.sender⟩ else ⟨s.toControl,s.sender,s.receiver⟩

def transfer (b : Bool) :=
  Task.mk ⟨!s.back,b,.test⟩ s.receiver 0

def ordinary (b : Bool) :=
  if s.pay=.test then {s with fast := b, pay := earn b, sender := s.sender-1}
  else {s with fast := b, pay := s.pay.after, receiver := s.receiver+1}

def remaining := (rate s.fast+1)*s.sender+s.pay.due

def onward :=
  if s.remaining=0 then s.transfer (!s.fast) else s.ordinary s.fast

theorem done : s.remaining=0 ↔ s.sender=0 ∧ s.pay=.test := by
  cases s with
  | mk q x y =>
    cases q with
    | mk d b p => cases b <;> cases p <;> simp [remaining,rate,Pay.due] <;> omega

theorem step : Two.step table s.report=s.onward.report := by
  cases s with
  | mk q x y =>
    cases q with
    | mk d b p =>
      cases d <;> cases p <;> cases x <;>
        simp [Two.step,table,onward,done,report,transfer,ordinary]

theorem lower (h : s.remaining≠0) : (s.ordinary s.fast).remaining+1=s.remaining := by
  rw [Ne,done] at h
  cases s with
  | mk q x y =>
    cases q with
    | mk d b p =>
      cases b <;> cases p <;> simp [ordinary,remaining,Pay.due,Pay.after,earn,rate] at * <;> omega

def start (d b : Bool) (n : Nat) := Task.mk ⟨d,b,.test⟩ n 0

def mass := rate s.fast*s.sender+s.pay.due+s.receiver

theorem saved (h : s.remaining≠0) : (s.ordinary s.fast).mass=s.mass := by
  rw [Ne,done] at h
  cases s with
  | mk q x y =>
    cases q with
    | mk d b p =>
      cases b <;> cases p <;> simp [ordinary,mass,Pay.due,Pay.after,earn,rate] at * <;> omega

theorem live : ¬Two.stopped table s.report := by
  rw [Two.stopped,report]
  split <;> simp only [table] <;> split <;> simp

end Task
end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Beacon
