import Rule30.BobbinLogicReturnCover

/-! The state after sweeping a word once at cursor zero determines
its response at every finite depth. A family of finite tests can also
force the converse for an individual target word, for competitors
of arbitrary length. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Normal
open Action (act below)
open Stack (Same)
open Energy (mass)
open Branch (sec)
set_option Elab.async false

def move (i : Digit) (u : Tape) := u.map (fun x => i+x)

theorem add (w : Tape) (i j : Digit) : sec w (i+j)=move i (sec w j) := by
  induction w generalizing j with
  | nil => rfl
  | cons r w ih =>
    have a : ∀i j r : Digit,next (i+j) r=i+next j r := by decide
    have b : ∀i j r : Digit,put (i+j) r=move i (put j r) := by decide
    rw [Energy.first,Energy.first,a,b,ih,move,move,move,List.map_append]

theorem uniform (w : Tape) (i : Digit) : sec w i=move i (sec w 0) := by
  simpa only [(show ∀i : Digit,i+0=i by decide)] using add w i 0

theorem same {u v : Tape} (a : send 0 u=send 0 v) : Same u v := by
  intro s
  cases s with
  | nil => rfl
  | cons i t =>
    rw [act,act,Action.translate,Action.translate v,a]
    change _::act (sec u i) t=_::act (sec v i) t
    rw [uniform,uniform v]
    exact congrArg (fun w : State => (i+(send 0 v).write)::act (move i w.ones) t) a

theorem compact (u : Tape) : ∃v,Same u v ∧ v.length≤5*mass u+4 := by
  refine ⟨middle (steer 0 (send 0 u).write (sec u 0)),same ?_,?_⟩
  · rw [step2,chosen];rfl
  rw [middle,List.length_map,←Energy.mass.length u 0]
  exact cost ..

def Equivalent (u v : Tape) := ∀i,Same (move i u) (move i v)
def Excludes (u : Tape) (d : Digit) :=
  ∃i s,mass (below (move i u) s)=0 ∧ 0<mass (below [i+d] s)

def Clear : Tape → Prop
  | [] => True
  | i::w => (∀d,d≠i → Excludes (i::w) d) ∧ Clear w

variable {a b u v : Tape} {d i : Digit}

theorem children (e : Same a b) : Equivalent (sec a 0) (sec b 0) := by
  intro p
  rw [←uniform,←uniform]
  exact e.sectionAt [p]

theorem impossible (e : Equivalent u (d::v)) (t : Excludes u d) : False := by
  obtain ⟨p,s,x,y⟩ := t
  have z := Stack.Countdown.empty ((e p).sectionAt s) x
  change mass (below ([p+d]++move p v) s)=0 at z
  rw [Action.below.product,Energy.mass.join] at z
  omega

theorem empty (u : Tape) (d : Digit) : ¬Equivalent [] (d::u) := by
  intro e
  refine impossible e ⟨0-d,[],rfl,?_⟩
  rw [show ∀d : Digit,0-d+d=0 by decide]
  decide

theorem cancel (e : Equivalent (i::u) (i::v)) : Equivalent u v := by
  intro p s
  obtain ⟨t,rfl⟩ := Stack.Countdown.surject [p+i] s
  rw [←Action.append,←Action.append]
  exact e p t

theorem unique (c : Clear u) (e : Equivalent u v) : u=v := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => rfl
    | cons d v => exact (empty v d e).elim
  | cons i u ih =>
    cases v with
    | nil => exact (empty u i (fun p => (e p).symm)).elim
    | cons d v =>
      have a : d=i := by
        apply Classical.byContradiction
        intro h
        exact impossible e (c.1 d h)
      subst d
      exact congrArg (List.cons i) (ih c.2 (cancel e))

theorem determines (c : Clear (sec a 0)) : Same a b ↔ send 0 a=send 0 b := by
  refine ⟨fun e => ?_,same⟩
  have h := (List.cons.inj (e [0])).1
  change State.mk (send 0 a).write (sec a 0)=State.mk (send 0 b).write (sec b 0)
  rw [h,unique c (children e)]

theorem bound (c : Clear (sec a 0)) (e : Same a b) : mass b=mass a := by
  rw [←Energy.mass.length b 0,←Energy.mass.length a 0,unique c (children e)]

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Normal
