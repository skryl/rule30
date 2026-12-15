import Rule30.TwoFeedbackCross

/-!
The fourth return takes twice as many turns as any of the first
three. Composition below preserves the physical phase code, the
whole unread tape and a data-independent running time.
-/
namespace Rule30.Two.Feedback.Control.Cross
open Recurrent Recurrent.Line

abbrev Symbol := Fin 4
abbrev Program := List Symbol

def old (q : Symbol) : Letter := ⟨q.val%3,by omega⟩

def apply (q : Symbol) (l : Level) := if q=3 then cross l else Control.act (old q) l
def time (q : Symbol) := if q=3 then 2 else 1
def runOne (q : Symbol) (y : Row) := if q=3 then tape y else slot (old q) y

def eval : Program → Level → Level
  | [],l => l
  | q::w,l => eval w (apply q l)

def cost : Program → Nat
  | [] => 0
  | q::w => time q+cost w

def load : Program → Row → Row
  | [],y => y
  | q::w,y => runOne q (load w y)

def Live (r : Row) (w : Program) (y : Row) (l : Level) := At r (load w y) (phase l)

theorem add (u v : Program) : cost (u++v)=cost u+cost v := by
  induction u with
  | nil => rw [List.nil_append,cost,Nat.zero_add]
  | cons q u ih => rw [List.cons_append,cost,ih,cost,Nat.add_assoc]

theorem compose (u v : Program) (l : Level) : eval (u++v) l=eval v (eval u l) := by
  induction u generalizing l with
  | nil => rfl
  | cons q u ih => rw [List.cons_append,eval,ih,eval]

variable {r y : Row} {q : Symbol} {u v : Program} {l : Level}

theorem Live.next (a : Live r (q::v) y l) :
    Live (frame r (42*time q)) v y (apply q l) := by
  unfold Live at *
  rw [load,runOne] at a
  unfold time apply
  by_cases h : q=3
  · rw [if_pos h] at a
    rw [if_pos h,if_pos h]
    exact transfer a
  rw [if_neg h] at a
  rw [if_neg h,if_neg h]
  exact Holds.next (w:=[]) (y:=load v y) (q:=old q) a

theorem Live.execute (a : Live r (u++v) y l) :
    Live (frame r (42*cost u)) v y (eval u l) := by
  induction u generalizing r l with
  | nil => rw [cost,Nat.mul_zero,frame_zero];exact a
  | cons q u ih =>
    rw [List.cons_append] at a
    rw [cost,Nat.mul_add,frame_add,eval]
    exact ih a.next

theorem Live.read (a : Live r u y l) :
    r 40=low l ∧ r 77=high l ∧ run r 1 72=decide (l=0) :=
  Holds.read (w:=[]) (y:=load u y) a

/-- The new instruction copies Y into PC and the complement
of PC into Y. Both signals are returned at their original ports. -/
theorem feedback (l : Level) : low (cross l)=(!high l) ∧ high (cross l)=low l := by
  decide +revert +kernel

theorem rupture : low 1=low 3 ∧ low (cross 1)≠low (cross 3) := by decide

/-- These two words induce full permutations on all four inputs. -/
def swap : Program := [3,0,0,0,3]
def cycle : Program := [3,0]

theorem actions (l : Level) :
    eval swap l=[1,0,2,3][l.val]! ∧ eval cycle l=[2,0,1,3][l.val]! := by
  decide +revert +kernel

theorem noncommuting :
    cost (swap++cycle)=cost (cycle++swap) ∧
    eval (swap++cycle) 0=0 ∧ eval (cycle++swap) 0=2 := by decide +kernel

end Rule30.Two.Feedback.Control.Cross
