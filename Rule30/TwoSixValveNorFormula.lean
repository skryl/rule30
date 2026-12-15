import Rule30.TwoSixValveNorStep

/-!
A finite NOR formula defines a fixed straight-line program.
All wire choices, including the next two scratch addresses,
are determined before any input symbol is inspected.
-/
namespace Rule30.Two.Six.Valve.Nor
open Ray.Field (Board Calibrated)
open Arithmetic (Tape)

inductive Form where
  | tap (i : Nat)
  | gate (left right : Form)
  deriving Repr

namespace Form

def eval (x : Tape) : Form → Bool
  | .tap i => x i
  | .gate l r => nor (eval x l) (eval x r)

def width : Form → Nat
  | .tap _ => 0
  | .gate l r => l.width+r.width+2

def wire : Form → Nat → Nat
  | .tap i, _ => i
  | .gate l r, b => b+l.width+r.width+1

def Safe : Form → Nat → Prop
  | .tap i, n => i<n
  | .gate l r, n => l.Safe n ∧ r.Safe n

def Run (s : Board) (r : Nat) : Form → Nat → Nat → Nat → Prop
  | .tap _, _, a, b => b=a
  | .gate l x, i, a, b =>
    ∃ t u, Run s r l i a t ∧ Run s r x (i+l.width) t u ∧
      Step s r (i+l.width+x.width) (l.wire i) (x.wire (i+l.width)) u b

structure Result (s : Board) (r i : Nat) (e : Form) (a b : Nat) : Prop where
  old : ∀ j, j<i → bit s b r j=bit s a r j
  out : bit s b r (e.wire i)=eval (bit s a r) e
  time : a+e.width/2≤b

variable {s : Board} {r i j a b c : Nat} {e : Form} {x y : Tape}

theorem Safe.up (g : e.Safe i) (l : i≤j) : e.Safe j := by
  induction e with
  | tap => exact Nat.lt_of_lt_of_le g l
  | gate _ _ m n => exact ⟨m g.1,n g.2⟩

theorem Safe.ext (g : e.Safe i) (l : ∀ j, j<i → x j=y j) : eval x e=eval y e := by
  induction e with
  | tap => exact l _ g
  | gate _ _ m n => rw [eval,eval,m g.1,n g.2]

theorem Safe.wire (g : e.Safe i) : e.wire i<i+e.width := by
  cases e with
  | tap => exact g
  | gate => simp only [Form.wire,width];omega

theorem even (e : Form) : e.width%2=0 := by
  induction e with
  | tap => rfl
  | gate _ _ p q => rw [width];omega

theorem run (h : Calibrated s) (l : r<i) (g : e.Safe i) (a : Nat) :
    ∃ b, Run s r e i a b := by
  induction e generalizing i a with
  | tap => exact ⟨a,rfl⟩
  | gate u v p q =>
    obtain ⟨t,m⟩ := p l g.1 a
    have y := g.2.up (Nat.le_add_right i u.width)
    obtain ⟨b,x⟩ := q (by omega) y t
    obtain ⟨_,z⟩ := step h (by omega : r<i+u.width+v.width)
      (Nat.lt_of_lt_of_le g.1.wire (Nat.le_add_right ..)) y.wire b
    exact ⟨_,_,_,m,x,z⟩

theorem Run.unique (g : Run s r e i a b) (f : Run s r e i a c) : b=c := by
  induction e generalizing i a b c with
  | tap => exact Eq.trans g (Eq.symm f)
  | gate _ _ p q =>
    obtain ⟨_,_,x,y,z⟩ := g
    obtain ⟨_,_,x',y',z'⟩ := f
    rw [←p x x'] at y'
    rw [←q y y'] at z'
    exact z.unique z'

theorem Run.result (h : Calibrated s) (l : r<i) (g : e.Safe i) (t : Run s r e i a b) :
    Result s r i e a b := by
  induction e generalizing i a b with
  | tap k =>
    change b=a at t
    subst b
    exact ⟨fun _ _ => rfl,rfl,by simp [width]⟩
  | gate u v p q =>
    obtain ⟨d,c,f,y,z⟩ := t
    have m := p l g.1 f
    have vw := g.2.up (Nat.le_add_right i u.width)
    have n := q (by omega) vw y
    have x := z.answer h (by omega) (Nat.lt_of_lt_of_le g.1.wire (Nat.le_add_right ..)) vw.wire
    refine ⟨fun j k => (x.old _ (by omega)).trans ((n.old _ (by omega)).trans (m.old _ k)),?_,?_⟩
    · rw [wire,x.out,n.old _ g.1.wire,m.out,n.out,g.2.ext m.old,eval]
    have a0 := m.time
    have b0 := n.time
    have c0 := x.later
    have p0 := even u
    have q0 := even v
    rw [width];omega

end Form
end Rule30.Two.Six.Valve.Nor
