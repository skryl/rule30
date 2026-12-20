import Rule30.BobbinLogicReturnCallsAgesDirectPrismFront

/-! Replay a pair of controls on the actual phase path. Each extra
state carries the head, one dividing group, one multiplying unit and
both controls. Exhausting a test budget leaves the answer open. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Ages.Fold.Prism.Orbit
open Drift (Sends)
open Action (act below rep)
open Tail.Pulse.Lock (row)
set_option Elab.async false
set_option maxRecDepth 12000

structure Model where
  phase : Digit
  head : Tape
  active : Tape
  middle : Tape
  passive : Tape
  last : Tape

def start (b : Bool) (m t : Tape) : Model :=
  ⟨3,units (digit b),units 5,m,[2],t⟩

def path (c : Model) (s : Tape) :=
  ∃x h,Sends s c.head x [] ∧ Sends x c.active x unitWord ∧
    act c.middle x=h ∧ Sends h c.passive h (rep [2] 5) ∧
    c.phase::act c.last h=s++[3]

def first (c : Model) := (send c.phase c.head).write

def second (c : Model) := (send (first c) c.middle).write

def holds (c : Model) :=
  (send (first c) c.active).write=first c ∧
  (send (second c) c.passive).write=second c

def next (c : Model) : Model :=
  ⟨(send (second c) c.last).write,row c.phase c.head,row (first c) c.active,
   row (first c) c.middle,row (second c) c.passive,row (second c) c.last⟩

def locked (c : Model) :=
  c.phase=4 ∧ (3:Digit)∉c.head ∧ (3:Digit)∉c.middle ∧ (3:Digit)∉c.last

def target (c : Model) :=
  c.phase=3 ∧ c.head=[] ∧ c.active=unitWord ∧ c.passive=rep [2] 5

instance (c : Model) : Decidable (holds c) := by unfold holds;infer_instance
instance (c : Model) : Decidable (locked c) := by unfold locked;infer_instance
instance (c : Model) : Decidable (target c) := by unfold target;infer_instance

variable {c : Model} {s : Tape} {p : Digit} {m t : Tape} {b : Bool}

theorem finish (h : path c []) : target c := by
  obtain ⟨x,y,a,d,z,k,e⟩ := h
  have g : []=x := a.1
  subst x
  have f : []=y := z
  subst y
  exact ⟨(List.cons.inj e).1,a.2,d.2,k.2⟩

theorem advance (h : path c (p::s)) : holds c ∧ path (next c) s := by
  obtain ⟨x,y,a,d,z,k,e⟩ := h
  rw [List.cons_append] at e
  obtain ⟨r,e⟩ := List.cons.inj e
  subst p
  have u := a.1
  rw [act] at u
  subst x
  rw [act] at z
  subst y
  rw [act] at e
  have j := List.cons.inj d.1
  have l := List.cons.inj k.1
  refine ⟨⟨j.1,l.1⟩,_,_,⟨rfl,a.2⟩,⟨j.2,d.2⟩,rfl,⟨l.2,k.2⟩,(List.cons.inj e).2⟩

theorem stays (h : locked c) : locked (next c) := by
  have f : first c=4 := (Ring.zero h.2.1 _).trans h.1
  have t : second c=4 := (Ring.zero h.2.2.1 _).trans f
  rw [locked,next]
  simp only [t,f,h.1]
  exact ⟨Ring.zero h.2.2.2 _, (Tail.Pulse.Lock.follows _ h.2.1).1,
    (Tail.Pulse.Lock.follows _ h.2.2.1).1,(Tail.Pulse.Lock.follows _ h.2.2.2).1⟩

theorem openPath (h : path c s) : ¬locked c := by
  induction s generalizing c with
  | nil =>
    intro z
    exact (show (3:Digit)≠4 by decide) ((finish h).1.symm.trans z.1)
  | cons p s ih => exact fun z => ih (advance h).2 (stays z)

def test : Nat → Model → Bool
  | 0,_ => true
  | n+1,c => decide (target c) || (decide (holds c) && !decide (locked c) && test n (next c))

theorem passes (h : path c s) (n : Nat) : test n c=true := by
  induction n generalizing c s with
  | zero => rfl
  | succ n ih =>
    cases s with
    | nil => rw [test,decide_eq_true (finish h),Bool.true_or]
    | cons p s =>
      rw [test,decide_eq_true (advance h).1,decide_eq_false (openPath h),ih (advance h).2]
      simp

theorem replace {u v : Tape} (h : path (start b m t) s) (a : Same u m) (d : Same v t) :
    path (start b u v) s := by
  obtain ⟨x,y,h,f,j,g,e⟩ := h
  refine ⟨x,y,h,f,(Normal.same a x).trans j,g,?_⟩
  change (3:Digit)::act v y=_
  rw [Normal.same d y]
  exact e

theorem required (h : Front.live b m t) (n : Nat) :
    test n (start b (spell (root m) (image m)) (spell (root t) (image t)))=true := by
  obtain ⟨s,x,y,d,k,g,r,z,_⟩ := h
  have p : path (start b m t) (3::s) :=
    ⟨x,y,d,k,g,r,congrArg (List.cons 3) z⟩
  exact passes (replace p (rewriteAs rfl) (rewriteAs rfl)) n

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Ages.Fold.Prism.Orbit
