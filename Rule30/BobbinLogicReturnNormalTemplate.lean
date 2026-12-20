import Rule30.BobbinLogicReturnNormalSeries

/-! One unknown word repeated in several gaps. At any layer of the
phase filtration a correction of the word can be moved through all
the fixed words. Its effect is to the power of the gap count. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Normal.Solver
open Action (act inv rep)
open Branch (Same Rel Valid)
set_option Elab.async false

structure Template where
  head : Tape
  stops : List Tape

def body (x : Tape) : List Tape → Tape
  | [] => []
  | w :: ws => x ++ (w ++ body x ws)

def Template.fill (p : Template) (x : Tape) := p.head ++ body x p.stops
def Template.size (p : Template) := p.stops.length
def fixed (w : Tape) : Template := ⟨w,[]⟩
def hole : Template := ⟨[],[[]]⟩

theorem fill_fixed (w x : Tape) : (fixed w).fill x=w := List.append_nil _
theorem fill_hole (x : Tape) : (hole).fill x=x := List.append_nil _

variable {n : Nat} {R S : Rel} {x y e : Tape}

theorem fill.congr (h : Valid n R) (g : R x y) (p : Template) :
    R (p.fill x) (p.fill y) := by
  apply h.left
  induction p.stops with
  | nil => exact h.refl _
  | cons w ws ih => exact h.both g (h.left _ ih)

theorem Layer.fill (l : Layer n R S) (g : R e []) (p : Template) (x : Tape) :
    S (p.fill (x++e)) (p.fill x++rep e p.size) := by
  unfold Template.fill Template.size
  rw [List.append_assoc]
  apply l.s.left
  induction p.stops with
  | nil => exact l.s.refl _
  | cons w ws ih =>
    rw [body,body,List.length_cons,Action.rep.back]
    have a := l.slide g (w++body (x++e) ws)
    have b := l.s.right (l.s.left w ih) e
    simpa only [List.append_assoc] using l.s.left x (l.s.trans a b)

theorem Layer.correct (l : Layer n R S) (g : R e []) (p : Template) (x : Tape)
    (d : Nat) : S (p.fill (x++rep e d)) (p.fill x++rep e (d*p.size)) := by
  have u := l.r.rep g d
  have z : ∀k, rep [] k=[] := by intro k;induction k with
    | zero => rfl
    | succ k ih => rw [rep,ih];rfl
  rw [z] at u
  rw [Action.rep.mul]
  exact l.fill u p x

def gain (p q : Template) : Nat := (phase p.size-phase q.size).val^3

def Regular (p q : Template) := phase p.size ≠ phase q.size

theorem coefficient {p q : Template} (d : Regular p q) :
    phase (gain p q*p.size)=phase (1+gain p q*q.size) := by
  have z : ∀a b : Digit,a≠b → ((a-b).val^3*a.val)%5=(1+(a-b).val^3*b.val)%5 := by
    decide
  apply Fin.ext
  change (gain p q*p.size)%5=(1+gain p q*q.size)%5
  rw [Nat.mul_mod, Nat.add_mod, Nat.mul_mod (gain ..) q.size]
  have t := z (phase p.size) (phase q.size) d
  rw [Nat.mul_mod,Nat.add_mod,Nat.mul_mod _ (phase q.size).val] at t
  simp only [show ∀u : Digit,u.val%5=u.val by decide] at t
  exact t

variable {p q : Template}

def error (n : Nat) (p q : Template) (x : Tape) := inv n (p.fill x) ++ q.fill x

def update (n : Nat) (p q : Template) (x : Tape) :=
  x ++ rep (error n p q x) (gain p q)

theorem Layer.lift (l : Layer n R S) (d : Regular p q)
    (g : R (p.fill x) (q.fill x)) :
    S (p.fill (update n p q x)) (q.fill (update n p q x)) := by
  have e : R (error n p q x) [] :=
    l.r.trans (l.r.left _ (l.r.sym g)) (l.r.remove _)
  have z : S (p.fill x++error n p q x) (q.fill x) := dropLeft l.s _ _
  refine l.s.trans (l.correct e p x _) (l.s.trans ?_ (l.s.sym (l.correct e q x _)))
  refine l.s.trans (l.s.left _ (l.congr e (coefficient d))) ?_
  rw [Action.rep.add,show rep (error n p q x) 1=error n p q x by simp [rep],
    ←List.append_assoc]
  exact l.s.right z _

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Normal.Solver
