import Rule30.BobbinLogicReturnAction

/-! Dynamic controller families. A label may have infinitely many
representations, and the regenerated words need only agree with a
representative in all future phase contexts. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Stack.Cycle
open Energy (mass)
open Reel (ticks)
open Action (act)
set_option Elab.async false

def emits (p : Paths) (u v : Banks) :=
  Leads p.a u.front p.b v.front ∧ Leads p.c u.center p.d v.center ∧
    Leads p.e u.back p.f v.back

theorem emits.ofExact {p : Paths} {u v : Banks} (h : send p u v) : emits p u v :=
  ⟨Leads.exact h.1,Leads.exact h.2.1,Leads.exact h.2.2⟩

theorem emits.assemble {p : Paths} {u v : Banks} {x y m n : Nat}
    (h : emits p u v) (l : Drift.Sends p.b (ticks 0 x) p.c (ticks 0 m))
    (r : Drift.Sends p.d (ticks 0 y) p.e (ticks 0 n)) :
    Leads p.a (body u x y) p.f (body v m n) :=
  (((h.1.join (Leads.exact l)).join h.2.1).join (Leads.exact r)).join h.2.2

theorem emits.incLeft {u v : Banks} (h : emits incX u (xmark v)) (x y : Nat) :
    Alike (turns (run u x y) 50) (run v (5*x+1) y) := by
  have e := h.assemble (times x) (keep y)
  have m : body (xmark v) (5*x) y=body v (5*x+1) y := by
    simp only [body,xmark,Reel.ticks_add,List.append_assoc]
    rfl
  rw [m] at e
  exact e.result rfl

theorem emits.incRight {u v : Banks} (h : emits incY u (ymark v)) (x y : Nat) :
    Alike (turns (run u x y) 50) (run v x (5*y+1)) := by
  have e := h.assemble (keep x) (times y)
  have m : body (ymark v) x (5*y)=body v x (5*y+1) := by
    simp only [body,ymark,Reel.ticks_add,List.append_assoc]
    rfl
  rw [m] at e
  exact e.result rfl

theorem emits.decLeft {u v : Banks} {b : Bool} (h : emits (decX b) u v) (x y : Nat) :
    Alike (turns (run u (5*x+b.toNat) y) 50) (run v x y) := by
  have e := (h.assemble (active b x) (passive false b y)).result (closed b)
  rw [show (decX b).a.length=50 by cases b <;> rfl] at e
  exact e

theorem emits.decRight {u v : Banks} {b : Bool} (h : emits (decY b) u v) (x y : Nat) :
    Alike (turns (run u x (5*y+b.toNat)) 50) (run v x y) := by
  have e := (h.assemble (passive true b x) (active b y)).result (closed b)
  rw [show (decY b).a.length=50 by cases b <;> rfl] at e
  exact e

theorem emits.quit {u : Banks} (h : emits stop u zero) (x y : Nat) :
    Alike (turns (run u x y) 50) ⟨0,[]⟩ :=
  (h.assemble (m:=0) (n:=0) (empty x) (empty y)).result rfl

variable {Q : Type}
abbrev Family (Q : Type) := Q → Banks → Prop

def rule (r : Family Q) (u : Banks) : Two.Instr Q → Prop
  | .incX t => ∃v,r t v ∧ emits incX u (xmark v)
  | .incY t => ∃v,r t v ∧ emits incY u (ymark v)
  | .decX n z => ∀b : Bool,∃v,r (if b then n else z) v ∧ emits (decX b) u v
  | .decY n z => ∀b : Bool,∃v,r (if b then n else z) v ∧ emits (decY b) u v
  | .halt => emits stop u zero

def Flexible (p : Q → Two.Instr Q) (r : Family Q) := ∀q u,r q u → rule r u (p q)

variable {p : Q → Two.Instr Q} {r : Family Q}

theorem Valid.flexible {f : Store Q} (g : Valid p f) : Flexible p (fun q u => u=f q) := by
  rintro q _ rfl
  have h := g q
  cases a : p q with
  | incX t | incY t =>
    rw [a,ok,accepts] at h
    exact ⟨_,rfl,emits.ofExact h⟩
  | decX n z | decY n z =>
    rw [a,ok,Bool.and_eq_true,accepts,accepts] at h
    intro b
    cases b
    · exact ⟨_,rfl,emits.ofExact h.1⟩
    · exact ⟨_,rfl,emits.ofExact h.2⟩
  | halt =>
    rw [a,ok,accepts] at h
    exact emits.ofExact h

theorem responds {a b s t : Tape} (h : Leads s a t b) (g : s.tail≠t.tail) :
    0<mass a := by
  apply Nat.pos_of_ne_zero
  intro z
  apply g
  rw [←h.1]
  cases s with
  | nil => rfl
  | cons i s =>
    have e : (Fifo.send i a).ones=[] := Energy.dead z i
    rw [act,e,Action.none]
    rfl

theorem powered {op : Two.Instr Q} {u : Banks} (h : rule r u op) (x y : Nat) :
    0<mass (body u x y) := by
  have g : 0<mass u.front ∨ 0<mass u.center := by
    cases op with
    | incX t =>
      obtain ⟨v,_,m⟩ := h
      exact .inl (responds m.1 (by decide))
    | incY t =>
      obtain ⟨v,_,m⟩ := h
      exact .inr (responds m.2.1 (by decide))
    | decX n z | decY n z =>
      obtain ⟨v,_,m⟩ := h false
      exact .inl (responds m.1 (by decide))
    | halt => exact .inl (responds h.1 (by decide))
  simp only [body,mass.join]
  omega

def showing (r : Family Q) (s : Two.Config Q) (z : State) :=
  ∃a,r s.pc a ∧ Alike z (run a (count s.x) (count s.y))

theorem action {s : Two.Config Q} {u : Banks} (g : rule r u (p s.pc))
    (a : ¬Two.stopped p s) :
    showing r (Two.step p s) (turns (run u (count s.x) (count s.y)) 50) := by
  rcases s with ⟨q,x,y⟩
  unfold Two.step
  unfold Two.stopped at a
  dsimp only at *
  cases e : p q with
  | incX t =>
    rw [e] at g
    obtain ⟨v,h,m⟩ := g
    exact ⟨v,h,m.incLeft _ _⟩
  | incY t =>
    rw [e] at g
    obtain ⟨v,h,m⟩ := g
    exact ⟨v,h,m.incRight _ _⟩
  | decX n z =>
    rw [e] at g
    cases x with
    | zero =>
      obtain ⟨v,h,m⟩ := g false
      exact ⟨v,h,m.decLeft 0 _⟩
    | succ x =>
      obtain ⟨v,h,m⟩ := g true
      exact ⟨v,h,m.decLeft (count x) _⟩
  | decY n z =>
    rw [e] at g
    cases y with
    | zero =>
      obtain ⟨v,h,m⟩ := g false
      exact ⟨v,h,m.decRight _ 0⟩
    | succ y =>
      obtain ⟨v,h,m⟩ := g true
      exact ⟨v,h,m.decRight _ (count y)⟩
  | halt => contradiction

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Stack.Cycle
