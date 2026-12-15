import Rule30.DoubleRelaySlopeMotion

/-!
The independent X and Y fields use the existing prefix frames.
Only the destination of the zero Y hold changes. The low exit
now has its own credit and debit labels.
-/
namespace Rule30.Two.Feedback.Five.Watch.Fold.Slope
open Pair (Task Many)
open Fixed (Bits)

def taskReports (u : Task) (q : Bool) : List Item :=
  match u with
  | .idle => []
  | .turn => samples 2 (test q 1 0)
  | .leave => samples (if q then 2 else 1) (test q 0 0)
  | .debit => samples 5 (drain q 0 4)
  | .bias b l => samples 5 (drain q 0 (sum b.toNat l))

def messages : List Task → Bool → List Item
  | [],_ => []
  | p::ps,q => taskReports p q++messages ps (p.act q)

theorem turn (a y : Nat) (q : Bool) :
    Run (test q (a+1) y) (taskReports .turn q) (test (!q) a y) := by
  cases q <;> exact .more (by simp [done,test,Two.stopped,code])
    (.more (by simp [done,advance,test,Two.stopped,Two.step,code]) (.nil _))

theorem leave (y : Nat) (q : Bool) :
    Run (test q 0 y) (taskReports .leave q) (drain q 0 y) := by
  cases q with
  | false => exact .more (by simp [done,test,Two.stopped,code]) (.nil _)
  | true =>
    exact .more (by simp [done,test,Two.stopped,code])
      (.more (by simp [done,advance,test,Two.stopped,Two.step,code]) (.nil _))

theorem earn (a y : Nat) (q : Bool) :
    Run (drain q a (y+4)) (taskReports .debit q) (drain q (a+1) y) := by
  cases q <;> apply five <;>
    simp [samples,taskReports,report,result,advance,drain,Two.step,code,done,Two.stopped,liftOp,Fold.table]

theorem bias (a : Nat) (q b l : Bool) :
    Run (drain q a (sum b.toNat l)) (taskReports (.bias b l) q)
      (scan a 0 ((Task.bias b l).act q)) := by
  cases q <;> cases b <;> cases l <;> apply five <;>
    first | rfl | simp [advance,drain,Two.step,code,done,Two.stopped,liftOp,Fold.table,sum,scan,amount]

variable {ps : List Task} {n : Nat}

theorem combine (ps vs : List Task) (q : Bool) :
    messages (ps++vs) q=messages ps q++messages vs (Pair.send ps q) := by
  induction ps generalizing q with
  | nil => rfl
  | cons p ps ih => rw [List.cons_append,Pair.send,messages,messages,ih,List.append_assoc]

theorem transfer (v : Many .turn n ps) (q : Bool) (y : Nat) :
    Run (test q n y) (messages ps q) (test (Layout.flip q n) 0 y) := by
  induction v generalizing q with
  | nil => exact .nil _
  | idle _ ih => exact ih q
  | @more n p _ ih =>
    rw [Clock.alternate]
    exact (turn n y q).join (ih (!q))

theorem collect (v : Many .debit n ps) (q : Bool) (a y : Nat) :
    Run (drain q a (y+4*n)) (messages ps q) (drain q (a+n) y) := by
  induction v generalizing a with
  | nil => rw [Nat.mul_zero];exact .nil _
  | idle _ ih => exact ih _
  | @more n p _ ih =>
    rw [show y+4*(n+1)=y+4*n+4 by omega,show a+(n+1)=a+1+n by omega]
    exact (earn a (y+4*n) q).join (ih (a+1))

theorem program (xs bs : Bits) (b l : Bool) :
    Run (entry (value xs) (value (l::b::bs))) (messages (Pair.start xs bs b l) false)
      (scan (value bs) 0 (Pair.carried (value xs) b l)) := by
  have h := Pair.many .turn xs 1
  have g := Pair.many .debit bs 1
  rw [Nat.mul_one] at h g
  have a := transfer h false (value (l::b::bs))
  have e := collect g (Pair.low (value xs)) 0 (sum b.toNat l)
  rw [Nat.zero_add,show sum b.toNat l+4*value bs=value (l::b::bs) by
    rw [value,value];unfold sum;omega] at e
  have f := ((a.join (leave _ _)).join e).join (bias _ _ b l)
  have c : Pair.send _ false=Pair.low (value xs) := (Pair.transfer h false 0).2
  rw [Pair.start,combine,c,messages,show Task.leave.act (Pair.low (value xs))=Pair.low (value xs)
      from rfl,combine,(Pair.collect g _ 0 0).2]
  simp only [messages,List.append_nil,List.append_assoc] at f ⊢
  exact f

end Rule30.Two.Feedback.Five.Watch.Fold.Slope
