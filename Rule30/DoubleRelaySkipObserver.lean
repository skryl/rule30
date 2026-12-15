import Rule30.DoubleRelaySkipTag

/-!
One 143-tick frame always contains a transparent ten-digit
prefix followed by one physical operation. The observer uses
only the head and the five raw command pins, plus a stop tag.
-/
namespace Rule30.Two.Feedback.Five.Watch.Fold.Skip
open Wire (At Tape site flow)

def Task.command : Task → OutPort.Digit
  | .turn | .last | .choose true => 2
  | .close false _ | .exit true => 1
  | _ => 0

def Task.pad (u : Task) := Skip.tag u.tag++[0,0,0,0]
def Task.record (u : Task) := u.pad++[u.command]
def tape (ps : List Task) := ps.flatMap Task.record
def op (x : Row) (s : Int) := decode (read x s)
def say (x : Row) (s : Int) := (op x s).emit (x s)
def stop (x : Row) (s : Int) := op x s=.finish

set_option maxRecDepth 2500 in
inductive Observed : Row → Int → Nat → List Item → Prop where
  | done {x s} (h : stop x s) : Observed x s 1 (say x s)
  | step {x s n rs} (h : ¬stop x s)
      (next : Observed (run x 143) (s-99) n rs) :
      Observed x s (n+1) (say x s++rs)

variable {m n l : Nat} {x : Row} {s : Int} {rs vs : List Item} {q : Bool}
variable {ps : List Task} {u : Task} {ds : Tape}

theorem Observed.unique (h : Observed x s n rs) (g : Observed x s l vs) :
    n=l ∧ rs=vs := by
  induction h generalizing l vs with
  | done e =>
    cases g with
    | done _ => exact ⟨rfl,rfl⟩
    | step d _ => contradiction
  | step e _ ih =>
    cases g with
    | done _ => contradiction
    | step _ z =>
      obtain ⟨rfl,rfl⟩ := ih z
      exact ⟨rfl,rfl⟩

theorem cost (u : Task) : u.record.length=11 := rfl
theorem padLength (u : Task) : u.pad.length=10 := rfl

theorem unchanged (u : Task) (q : Bool) : flow u.pad q=q := by
  rw [Task.pad,joined,clear _ q]
  cases q <;> rfl

theorem update (u : Task) (q : Bool) : OutPort.sign u.command q=u.act q := by
  cases u with
  | choose b | exit b => cases b <;> cases q <;> decide
  | close b c => cases b <;> cases c <;> cases q <;> decide
  | _ => cases q <;> rfl

theorem effect (u : Task) (q : Bool) : flow u.record q=u.act q := by
  rw [Task.record,joined,unchanged]
  exact update _ _

theorem length (x y : Tape) (e : x.length=11) :
    (x++y).length=11+y.length := by rw [List.length_append,e]

theorem drift (m : Nat) (u : Task) (ds : Tape) :
    site m (u.record++ds).length-99=site m ds.length := by
  rw [length _ _ (cost _)]
  unfold site Window.center
  omega

theorem move (h : At m x (u.record++ds) q) :
    At m (run x 143) ds (u.act q) := by
  have e := consume h
  rw [cost,effect] at e
  exact e

theorem strand (ps : List Task) (q : Bool) :
    (tape ps).length=11*ps.length ∧ flow (tape ps) q=send ps q := by
  induction ps generalizing q with
  | nil => exact ⟨rfl,rfl⟩
  | cons p ps ih =>
    change (p.record++tape ps).length=_ ∧ flow (p.record++tape ps) q=_
    rw [List.length_append,cost,(ih q).1,List.length_cons,joined,effect,(ih _).2,send]
    exact ⟨by omega,rfl⟩

theorem walk (h : At m x (tape ps++ds) q) :
    At m (run x (143*ps.length)) ds (send ps q) := by
  have a := consume h
  rw [(strand _ q).1,(strand _ q).2,←Nat.mul_assoc] at a
  exact a

theorem identify (h : At m x (u.record++ds) q) :
    let j := site m (u.record++ds).length
    op x j=u ∧ say x j=u.emit q := by
  have d := h.bit
  have a : op x (site m (u.record++ds).length)=u := by
    simp only [Task.record,Task.pad,List.append_assoc] at h ⊢
    rw [op,known h,retract]
  exact ⟨a,by rw [say,a,d]⟩

theorem consTape (u : Task) (ps : List Task) : tape (u::ps)=u.record++tape ps :=
  List.flatMap_cons

theorem trace (e : Task.finish ∉ ps) (h : At m x (tape (ps++[.finish])) q) :
    Observed x (site m (tape (ps++[.finish])).length) (ps++[Task.finish]).length
      (messages (ps++[.finish]) q) := by
  induction ps generalizing x q with
  | nil =>
    rw [List.nil_append,consTape] at h ⊢
    have a := identify h
    rw [messages,messages,List.append_nil (Task.finish.emit q),←a.2]
    exact .done a.1
  | cons p ps ih =>
    simp only [List.mem_cons,not_or] at e
    rw [List.cons_append,consTape] at h ⊢
    have a := identify h
    have z := ih e.2 (move h)
    rw [←drift m p] at z
    rw [List.length_cons,messages,←a.2]
    exact .step (fun v => e.1 (Eq.trans (show op x _=.finish from v).symm a.1)) z

end Rule30.Two.Feedback.Five.Watch.Fold.Skip
