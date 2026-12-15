import Rule30.DoubleRelaySkip

/-!
The raw mode during a pair of credits says whether this pair
returns two units, returns one unit, or belongs to a skipped pass.
The last sign of a frame carries the mode to its successor.
-/
namespace Rule30.Two.Feedback.Five.Watch.Fold.Skip

inductive Task where
  | idle | debit | choose (b : Bool) | pair (b : Bool)
  | last | finish | close (b c : Bool)
  | turn | leave | preDebit | preCredit | bias (b : Bool) | exit (empty : Bool)
  deriving DecidableEq, Repr

def Task.act : Task → Bool → Bool
  | .turn,q | .last,q | .choose true,q => !q
  | .close false _,_ | .exit true,_ => false
  | _,q => q

def Task.emit (u : Task) (q : Bool) : List Item :=
  match u with
  | .idle => []
  | .turn => samples 1 (test q 1 0)
  | .leave => samples 1 (test q 0 0)
  | .preDebit => if q then samples 3 (charge true 0 2) else []
  | .bias b => if q then samples (if b then 2 else 1) (charge true 0 b.toNat) else []
  | .preCredit => if q then samples 2 (pay false 1 0) else []
  | .exit _ => if q then samples 1 (pay false 0 0) else []
  | .debit => if q then [] else samples 3 (charge false 0 2)
  | .choose b => if q then [] else samples (if b then 4 else 3) (charge false 1 b.toNat)
  | .pair b => if q=b then samples (if q then 3 else 4) (pay q 2 0) else []
  | .close b c => if q=b then samples (if c then (if q then 2 else 3) else 1)
      (pay q c.toNat 0) else []
  | .last => if q then [] else samples 3 (loop 1)
  | .finish => if q then [] else samples 2 (loop 0)

def send : List Task → Bool → Bool
  | [],q => q
  | p::ps,q => send ps (p.act q)

def messages : List Task → Bool → List Item
  | [],_ => []
  | p::ps,q => p.emit q++messages ps (p.act q)

structure Stage (s : Config) (q : Bool) (ps : List Task) (z : Config) (r : Bool) : Prop where
  move : Run s (messages ps q) z
  update : send ps q=r

variable {s z t : Config} {q r w : Bool} {ps vs : List Task}
theorem combined (ps vs : List Task) (q : Bool) :
    send (ps++vs) q=send vs (send ps q) ∧
    messages (ps++vs) q=messages ps q++messages vs (send ps q) := by
  induction ps generalizing q with
  | nil => exact ⟨rfl,rfl⟩
  | cons p ps ih =>
    rw [List.cons_append,send,messages,send,messages,(ih _).1,(ih _).2,List.append_assoc]
    exact ⟨rfl,rfl⟩

theorem Stage.join (a : Stage s q ps z r) (b : Stage z r vs t w) :
    Stage s q (ps++vs) t w := by
  constructor
  · rw [(combined _ _ _).2,a.update];exact a.move.join b.move
  rw [(combined _ _ _).1,a.update,b.update]

theorem single {u : Task} (a : Run s (u.emit q) z) (b : u.act q=r) : Stage s q [u] z r := by
  constructor
  · rw [messages,messages,List.append_nil];exact a
  exact b

theorem turn (a y : Nat) (q : Bool) :
    Run (test q (a+1) y) (Task.turn.emit q) (test (!q) a y) := by
  apply one <;> first | rfl | simp [done,test,Two.stopped,code]

theorem leave (y : Nat) (q : Bool) :
    Run (test q 0 y) (Task.leave.emit q) (charge q 0 y) := by
  apply one <;> first | rfl | simp [done,test,Two.stopped,code]

theorem debit (a y : Nat) :
    Run (charge false a (y+2)) (Task.debit.emit false) (charge false (a+1) y) := by
  apply three <;> first | rfl | simp [done,advance,charge,Two.step,Two.stopped,code]

theorem header (a : Nat) (b : Bool) :
    Run (charge false (a+1) b.toNat) ((Task.choose b).emit false) (pay b (a+1) 0) := by
  cases b
  · apply three <;> first | rfl | simp [done,advance,charge,Two.step,Two.stopped,code]
  apply four <;> first | rfl | simp [done,advance,charge,Two.step,Two.stopped,code]

def rate (b : Bool) := if b then 1 else 2

theorem credit (a y : Nat) (b : Bool) :
    Run (pay b (a+2) y) ((Task.pair b).emit b) (pay b a (y+rate b)) := by
  cases b
  · apply four <;> first | rfl | simp [done,advance,pay,Two.step,Two.stopped,code]
  apply three <;> first | rfl | simp [done,advance,pay,Two.step,Two.stopped,code]

def extra (b c : Bool) := if b then 0 else c.toNat

theorem close (y : Nat) (b c : Bool) :
    Run (pay b c.toNat y) ((Task.close b c).emit b) (loop (y+extra b c)) := by
  cases b <;> cases c
  · apply one <;> first | rfl | simp [done,pay,Two.stopped,code]
  · apply three <;> first | rfl | simp [done,advance,pay,Two.step,Two.stopped,code]
  · apply one <;> first | rfl | simp [done,pay,Two.stopped,code]
  apply two <;> first | rfl | simp [done,advance,pay,Two.step,Two.stopped,code]

theorem last : Run (loop 1) (Task.last.emit false) (finish true) := by
  apply three <;> first | rfl | simp [done,advance,loop,charge,Two.step,Two.stopped,code]

theorem final : Run (loop 0) (Task.finish.emit false) (finish false) := by
  apply two <;> first | rfl | simp [done,advance,loop,charge,Two.step,Two.stopped,code]

theorem preDebit (a y : Nat) :
    Run (charge true a (y+2)) (Task.preDebit.emit true) (charge true (a+1) y) := by
  apply three <;> first | rfl | simp [done,advance,charge,Two.step,Two.stopped,code]

theorem bias (a : Nat) (b : Bool) :
    Run (charge true a b.toNat) ((Task.bias b).emit true) (pay false a 0) := by
  cases b
  · apply one <;> first | rfl | simp [done,charge,Two.stopped,code]
  apply two <;> first | rfl | simp [done,advance,charge,Two.step,Two.stopped,code]

theorem preCredit (a y : Nat) :
    Run (pay false (a+1) y) (Task.preCredit.emit true) (pay false a (y+1)) := by
  apply two <;> first | rfl | simp [done,advance,pay,Two.step,Two.stopped,code]

theorem exit (y : Nat) (e : Bool) :
    Run (pay false 0 y) ((Task.exit e).emit true) (loop y) := by
  apply one <;> first | rfl | simp [done,pay,Two.stopped,code]

end Rule30.Two.Feedback.Five.Watch.Fold.Skip
