import Rule30.ForwardLoomBobbinSpoolInput

/-! Identify all four intermediate FIFO words. The right operand
receives alternating 4 and 3 from the working controller, even
while the left operand and the reserve are changing. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Spool
open Action (act below rep)

def left (w : Tape) (j : Nat) := below w (high.take j)
def right (w : Tape) (j : Nat) := below w (pulse.take j)
def phaseAt (j : Nat) : Digit := if j%2=0 then 4 else 3
def stage (u v t : Tape) (j : Nat) :=
  State.mk 4 (left u j++left core j++right v j++right t j)
def atStage (u v t : Tape) (k j : Nat) :=
  stage (westAt u k) (eastAt v k) (below t (train k)) j

variable {u v t w x y : Tape} {j n k : Nat}

theorem front (a : act w x=y) (j : Nat) :
    act w (x.take j)=y.take j := by
  subst y
  induction j generalizing w x with
  | zero => simp [act]
  | succ j ih =>
    cases x with
    | nil => rfl
    | cons d x => rw [List.take_succ_cons,act,act,List.take_succ_cons,ih]

theorem Ready.remainder (g : Ready t n) (l : k<n) :
    Ready (below t (train k)) 1 := by
  have q := g.prefix (show k+1≤n by omega)
  have f := g.prefix (show k≤n by omega)
  rw [Ready,train,link,rep.add,rep.add,Action.extend] at q
  rw [Ready,train,link] at f
  rw [f] at q
  exact List.append_cancel_left q

theorem Ready.sweep (g : Ready t 1) (a : safe false u) (b : safe true v)
    (l : j≤4) : turns (entry u v t) j=stage u v t j := by
  have f : act u high=high := (expanded a).1
  have c : act (span u v++t) high=high := g.whole a b
  have e : high.take j=List.replicate j 4 := by
    have t : ∀r : Fin 5,high.take r.val=List.replicate r.val 4 := by decide
    exact t ⟨j,by omega⟩
  have s := front c j
  rw [e] at s
  rw [entry,held s,←e,Action.below.product,front (renew a b).1,span,
    Action.below.product,Action.append,front f,front engine.1,Action.below.product,front f]
  rfl

theorem Ready.stages (g : Ready t n) (a : safe false u) (b : safe true v)
    (l : k<n) (z : j≤4) :
    tape (input (span u v++t)) (4*k+j)=atStage u v t k j := by
  rw [launch,turns.add]
  have d := g.run a b (Nat.le_of_lt l)
  rw [entry] at d
  rw [d]
  have q := current a b k
  exact (g.remainder l).sweep q.2.1 q.2.2 z

theorem address (h : j<4) :
    high.take (j+1)=high.take j++[4] ∧
    pulse.take (j+1)=pulse.take j++[phaseAt j] := by
  exact (by decide : ∀i : Fin 4,high.take (i.val+1)=high.take i.val++[4] ∧
    pulse.take (i.val+1)=pulse.take i.val++[phaseAt i.val]) ⟨j,h⟩

theorem boundary (a : safe false u) (l : j<4) :
    (send 4 (left u j++left core j)).write=phaseAt j := by
  have f : act u high=high := (expanded a).1
  have e : act (u++core) high=pulse := by rw [Action.append,f,engine.1]
  have q := front e (j+1)
  rw [(address l).1,(address l).2,Action.extend,front e,Action.below.product,front f,act,act] at q
  exact (List.cons.inj (List.append_cancel_left q)).1

theorem passes (a : safe true v) (l : j<4) :
    send (phaseAt j) (right v j)=⟨phaseAt j,right v (j+1)⟩ := by
  have f : act v pulse=pulse := (expanded a).1
  have q := front f (j+1)
  rw [(address l).2,Action.extend,front f,act,act] at q
  have h := (List.cons.inj (List.append_cancel_left q)).1
  rw [right,right,(address l).2,Action.below.append,below,below]
  exact congrArg (fun d => State.mk d _) h

theorem noncommuting :
    (send 3 (send 4 [1]).ones).ones=[0] ∧
    (send 4 (send 3 [1]).ones).ones=[4] := by decide

end Rule30.ForwardLoom.Bobbin.Fifo.Spool
