import Rule30.DoubleRelayFramePair

/-!
The five kinds of initial frames have bounded report tables.
The actual counters during these groups are unbounded.
-/
namespace Rule30.Two.Feedback.Five.Watch.Fold.Pair

inductive Task where
  | idle
  | turn
  | leave
  | debit
  | bias (b l : Bool)
  deriving Repr, DecidableEq

def Task.act (u : Task) (q : Bool) :=
  match u with
  | .turn => !q
  | .bias b l => mix b (mix l q)
  | _ => q

def samples : Nat → Config → List Item
  | 0,_ => []
  | n+1,s => report s::samples n (advance s)

def Task.emit (u : Task) (q : Bool) : List Item :=
  match u with
  | .idle => []
  | .turn => samples 2 (test q 1 0)
  | .leave => samples (if q then 2 else 1) (test q 0 0)
  | .debit => samples 5 (drain q 0 4)
  | .bias b l => samples 5 (drain q 0 (sum b.toNat l))

theorem turn (a y : Nat) (q : Bool) :
    Run (test q (a+1) y) (Task.turn.emit q) (test (!q) a y) := by
  cases q <;> exact .more (by simp [done,test,Two.stopped,code])
    (.more (by simp [done,advance,test,Two.stopped,Two.step,code]) (.nil _))

theorem leave (y : Nat) (q : Bool) :
    Run (test q 0 y) (Task.leave.emit q) (drain q 0 y) := by
  cases q with
  | false => exact .more (by simp [done,test,Two.stopped,code]) (.nil _)
  | true =>
    exact .more (by simp [done,test,Two.stopped,code])
      (.more (by simp [done,advance,test,Two.stopped,Two.step,code]) (.nil _))

private theorem emitFive (s z : Config) {rs : List Item} (e : rs=samples 5 s)
    (p : advance (advance (advance (advance (advance s))))=z)
    (a : ¬done s) (b : ¬done (advance s)) (c : ¬done (advance (advance s)))
    (d : ¬done (advance (advance (advance s))))
    (f : ¬done (advance (advance (advance (advance s))))) : Run s rs z := by
  rw [e,←p]
  exact .more a (.more b (.more c (.more d (.more f (.nil _)))))

theorem debit (a y : Nat) (q : Bool) :
    Run (drain q a (y+4)) (Task.debit.emit q) (drain q (a+1) y) := by
  cases q <;> apply emitFive <;>
    simp [samples,Task.emit,report,result,advance,drain,Two.step,code,done,Two.stopped,liftOp,Fold.table]

theorem bias (a : Nat) (q b l : Bool) :
    Run (drain q a (sum b.toNat l)) ((Task.bias b l).emit q)
      (lift (Frame.scan a ((Task.bias b l).act q))) := by
  cases q <;> cases b <;> cases l <;> apply emitFive <;>
    first | rfl | simp [advance,drain,Two.step,code,done,Two.stopped,liftOp,Fold.table,sum]

end Rule30.Two.Feedback.Five.Watch.Fold.Pair
