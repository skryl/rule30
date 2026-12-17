import Rule30.BobbinLogicEnergySimultaneous

/-! After a common controller has taken over, two additional sweeps
suffice to force any common cursor. More generally the requested
cursor may depend arbitrarily on the incoming controller history. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Energy
open Action (act below)
open Branch (Same jump)
set_option Elab.async false

def now (v p : Tape) := (act v p).getLast?.getD 0
def advance (v p : Tape) := now v p + jump (below v p)

variable {n : Nat} {x : State} {v z s : Tape} {q : Digit}

theorem Cleared.nowAt (h : Cleared v x s q) (l : 0<s.length) :
    now v (act x.ones s)=q := by
  have e := h.1
  unfold Closed WithSuffix at e
  dsimp only at e
  rw [Action.append] at e
  have g : (act v (act x.ones s))≠[] := by
    intro a
    have d := congrArg List.length a
    rw [Action.length,Action.length,List.length_nil] at d
    omega
  have t := congrArg List.getLast? e
  cases a : act v (act x.ones s) with
  | nil => contradiction
  | cons i p =>
    rw [a,List.getLast?_concat] at t
    rw [now,a]
    change ((i::p).getLast?).getD 0=q
    have e : (i::p).getLast?=some q := t
    rw [e];rfl

theorem Cleared.changed (h : Cleared v x s q) (d : Same s.length z v) :
    Cleared z x s q := by
  obtain ⟨e,f⟩ := h
  refine ⟨?_,f⟩
  unfold Closed WithSuffix at *
  dsimp only at e ⊢
  rw [Action.append] at e
  rw [Action.append,d _ (Action.length ..),e]

theorem Cleared.more (h : Cleared v x s q) :
    Cleared v x (s++[q]) (q+jump (below v (act x.ones s))) := by
  refine ⟨?_,?_⟩
  · rw [Closed,Action.last,←List.cons_append,h.1,Action.shift]
    change s++[q]++[q+(send 0 (below (x.ones++v) s)).write]=_
    rw [Action.below.product,h.2,List.nil_append,Affine.endAt,
        (show ∀x : Digit,0+x=x by decide)]
  rw [Action.below.append,h.2]
  rfl

theorem lock (v : Tape) (n : Nat) (goal : Tape → Digit) :
    ∃z,Same (n+2) z v ∧ ∀x s q, s.length=n+1 → Cleared v x s q →
      Cleared z x (s++[q,advance v (act x.ones s)]) (goal (act x.ones s)) := by
  obtain ⟨u,a,b⟩ := adjustAll (n+1) v (now v) (fun p => goal p-advance v p)
  refine ⟨u,a,?_⟩
  intro x s q l h
  have c := h.nowAt (by omega)
  have e := h.more.changed (z:=u) (by rw [List.length_append,l];exact a)
  have g := e.more
  have t := b (act x.ones s) ((Action.length ..).trans l)
  rw [c] at t
  rw [Action.extend x.ones,h.2,Action.none,t,←c] at g
  have d (p : Tape) : now v p+jump (below v p)+(goal p-advance v p)=goal p :=
    (show ∀a b : Digit,a+(b-a)=b by decide) _ _
  rw [d,List.append_assoc] at g
  rw [←c]
  exact g

theorem uniform (L : Nat) (target : Digit) :
    ∃m v,∀x : State,x.ones.length≤L →
      ∃s : Tape,s.length=m ∧ Cleared v x s target ∧
        turns (WithSuffix x v) m=⟨target,below v (act x.ones s)⟩ := by
  obtain ⟨n,v,h⟩ := takeover L
  obtain ⟨z,a,d⟩ := lock v n (fun _ => target)
  refine ⟨n+3,z,?_⟩
  intro x l
  obtain ⟨s,q,e,r,_⟩ := h x l (n+1) (Nat.le_succ _)
  have g := d x s q e r
  have u : (s++[q,advance v (act x.ones s)]).length=n+3 := by simp [e]
  exact ⟨_,u,g,by rw [←u];exact g.actual⟩

end Rule30.ForwardLoom.Bobbin.Fifo.Energy
