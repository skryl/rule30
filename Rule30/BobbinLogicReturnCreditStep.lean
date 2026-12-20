import Rule30.BobbinLogicReturnCredit

/-! A local phase equation and two arithmetic equalities per
control edge suffice for every value of the two live counters. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Stack.Credit
open Cycle (emits incX incY decX decY stop zero)
set_option Elab.async false

variable {Q : Type}
abbrev Known (Q : Type) := Q → Frame → Prop

def modeAt (f : Format) (positive : Bool) := if positive then f.nonzero else !f.nonzero

def rule (f g : Format) (r : Known Q) (a : Frame) : Two.Instr Q → Prop
  | .incX t => ∃v k,r t v ∧ emits incX a.word (pad k v) ∧
      push f a.x v.x k.x ∧ stay a.y v.y k.y
  | .incY t => ∃v k,r t v ∧ emits incY a.word (pad k v) ∧
      stay a.x v.x k.x ∧ push g a.y v.y k.y
  | .decX n z => ∀b : Bool,∃v k,r (if b then n else z) v ∧
      emits (decX (modeAt f b)) a.word (pad k v) ∧
      pull f a.x v.x k.x b ∧ stay a.y v.y k.y
  | .decY n z => ∀b : Bool,∃v k,r (if b then n else z) v ∧
      emits (decY (modeAt g b)) a.word (pad k v) ∧
      stay a.x v.x k.x ∧ pull g a.y v.y k.y b
  | .halt => emits stop a.word zero

def Valid (f g : Format) (p : Q → Two.Instr Q) (r : Known Q) :=
  ∀q u,r q u → rule f g r u (p q)

def showing (f g : Format) (r : Known Q) (s : Two.Config Q) (z : State) :=
  ∃a,r s.pc a ∧ Alike z (field f g a s.x s.y)

variable {p : Q → Two.Instr Q} {r : Known Q} {f g : Format} {u v : Frame} {k : Zeros}

theorem xadd (h : emits incX u.word (pad k v)) (a : push f u.x v.x k.x)
    (b : stay u.y v.y k.y) (x y : Nat) :
    Alike (turns (field f g u x y) 50) (field f g v (x+1) y) := by
  have e := (h.assemble (times (amount f u.x x)) (keep (amount g u.y y))).result
    (p:=0) (q:=0) rfl
  change Alike _ (run (pad k v) _ _) at e
  rw [merge,pushed a,retained g b] at e
  exact e

theorem yadd (h : emits incY u.word (pad k v)) (a : stay u.x v.x k.x)
    (b : push g u.y v.y k.y) (x y : Nat) :
    Alike (turns (field f g u x y) 50) (field f g v x (y+1)) := by
  have e := (h.assemble (keep (amount f u.x x)) (times (amount g u.y y))).result
    (p:=0) (q:=0) rfl
  change Alike _ (run (pad k v) _ _) at e
  rw [merge,retained f a,pushed b] at e
  exact e

theorem step {s : Two.Config Q} (h : rule f g r u (p s.pc)) (a : ¬Two.stopped p s) :
    showing f g r (Two.step p s) (turns (field f g u s.x s.y) 50) := by
  rcases s with ⟨q,x,y⟩
  unfold Two.step
  unfold Two.stopped at a
  dsimp only at *
  cases e : p q with
  | incX t =>
    rw [e] at h
    obtain ⟨v,k,d,m,i,j⟩ := h
    exact ⟨v,d,xadd m i j _ _⟩
  | incY t =>
    rw [e] at h
    obtain ⟨v,k,d,m,i,j⟩ := h
    exact ⟨v,d,yadd m i j _ _⟩
  | decX n z =>
    rw [e] at h
    cases x with
    | zero =>
      obtain ⟨v,k,d,m,i,j⟩ := h false
      have w := m.decLeft (f.reserve+u.x) (amount g u.y y)
      rw [merge,tested i,retained g j] at w
      rw [field,reset]
      exact ⟨v,d,w⟩
    | succ x =>
      obtain ⟨v,k,d,m,i,j⟩ := h true
      have w := m.decLeft (f.units x+u.x) (amount g u.y y)
      rw [merge,pulled i,retained g j] at w
      rw [field,taken]
      exact ⟨v,d,w⟩
  | decY n z =>
    rw [e] at h
    cases y with
    | zero =>
      obtain ⟨v,k,d,m,i,j⟩ := h false
      have w := m.decRight (amount f u.x x) (g.reserve+u.y)
      rw [merge,retained f i,tested j] at w
      rw [field,reset]
      exact ⟨v,d,w⟩
    | succ y =>
      obtain ⟨v,k,d,m,i,j⟩ := h true
      have w := m.decRight (amount f u.x x) (g.units y+u.y)
      rw [merge,retained f i,pulled j] at w
      rw [field,taken]
      exact ⟨v,d,w⟩
  | halt => contradiction

theorem productive {op : Two.Instr Q} (h : rule f g r u op) (x y : Nat) :
    0<Energy.mass (field f g u x y).ones := by
  have m : 0<Energy.mass u.word.front ∨ 0<Energy.mass u.word.center := by
    cases op with
    | incX t =>
      obtain ⟨v,k,_,l,_⟩ := h
      exact .inl (Cycle.responds l.1 (by decide))
    | incY t =>
      obtain ⟨v,k,_,l,_⟩ := h
      exact .inr (Cycle.responds l.2.1 (by decide))
    | decX n z =>
      obtain ⟨v,k,_,l,_⟩ := h false
      exact .inl (Cycle.responds l.1 (by
        change (decX (modeAt f false)).a.tail≠(decX (modeAt f false)).b.tail
        cases modeAt f false <;> decide))
    | decY n z =>
      obtain ⟨v,k,_,l,_⟩ := h false
      exact .inl (Cycle.responds l.1 (by
        change (decY (modeAt g false)).a.tail≠(decY (modeAt g false)).b.tail
        cases modeAt g false <;> decide))
    | halt => exact .inl (Cycle.responds h.1 (by decide))
  simp only [field,run,body,Energy.mass.join]
  omega

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Stack.Credit
