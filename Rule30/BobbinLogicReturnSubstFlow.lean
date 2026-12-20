import Rule30.BobbinLogicReturnSubstDescent

/-! Weights on pairs of phase histories. If the two substitution
images have independent symbol counts modulo five, their path sums
determine all edge weights. The base case has no hidden phase.
The induction strips off an additive last cursor. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Subst
open Action (act below)
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false

def letter (a b : Tape) (i : Bool) := if i then b else a

theorem cons (a b : Tape) (i : Bool) (w : Word) :
    expand a b (i::w)=letter a b i ++ expand a b w := rfl

theorem append (a b : Tape) (u v : Word) :
    expand a b (u ++ v)=expand a b u ++ expand a b v := List.flatMap_append

abbrev Weight (α : Type) := Tape → Tape → Bool → α

def flow (a b : Tape) (f : Weight Digit) (p q : Tape) : Word → Digit
  | [] => 0
  | i::w => f p q i+flow a b f (act (letter a b i) p) (act (letter a b i) q) w

def Zero (a b : Tape) (u v : Word) (n m : Nat) (f : Weight Digit) :=
  ∀p q : Tape,p.length=n → q.length=m → flow a b f p q u=0 ∧ flow a b f p q v=0

def Trivial {α : Type} [OfNat α 0] (n m : Nat) (f : Weight α) :=
  ∀p q : Tape,p.length=n → q.length=m → ∀i,f p q i=0

def Rigid (a b : Tape) (u v : Word) (n m : Nat) :=
  ∀f : Weight Digit,Zero a b u v n m f → Trivial n m f

variable {a b p q : Tape} {u v : Word} {n m : Nat} {f : Weight Digit}

theorem flip (a b : Tape) (f : Weight Digit) (p q : Tape) (w : Word) :
    flow a b (fun y x => f x y) q p w=flow a b f p q w := by
  induction w generalizing p q with
  | nil => rfl
  | cons i w ih => rw [flow,flow,ih]

theorem Rigid.swap (h : Rigid a b u v n m) : Rigid a b u v m n := by
  intro f e p q l k
  have s : Zero a b u v n m (fun y x => f x y) := by
    intro x y c d
    rw [flip a b f,flip a b f]
    exact e _ _ d c
  exact h _ s q p k l

theorem scalar (a b : Tape) (f : Weight Digit) (w : Word) :
    flow a b f [] [] w=degree w (f [] [] false) (f [] [] true) := by
  induction w with
  | nil => rw [flow,degree.nil]
  | cons i w ih =>
    cases i
    · rw [flow,act,ih,degree.left]
    rw [flow,act,ih,degree.right]

theorem Rigid.start (h : Separates u v) (a b : Tape) : Rigid a b u v 0 0 := by
  intro f e p q l k i
  rw [List.length_eq_zero_iff.mp l,List.length_eq_zero_iff.mp k]
  obtain ⟨s,t⟩ := e [] [] rfl rfl
  rw [scalar] at s t
  exact (by cases i;exact (h _ _ s t).1;exact (h _ _ s t).2)

def diff (f : Weight Digit) : Weight Digit :=
  fun p q i => f (p.dropLast ++ [p.getLast?.getD 0+1]) q i-f p q i

theorem diff.last (p q : Tape) (d : Digit) (i : Bool) :
    diff f (p ++ [d]) q i=f (p ++ [d+1]) q i-f (p ++ [d]) q i := by
  simp [diff]

theorem diff.sum (a b : Tape) (f : Weight Digit) (p q : Tape) (d : Digit) (w : Word) :
    flow a b (diff f) (p ++ [d]) q w=
      flow a b f (p ++ [d+1]) q w-flow a b f (p ++ [d]) q w := by
  induction w generalizing p q d with
  | nil => rfl
  | cons i w ih =>
    have k (x y : Digit) : x+1+y=x+y+1 := by decide +revert
    have s (r t x y : Digit) : r-t+(x-y)=r+x-(t+y) := by decide +revert
    rw [flow,diff.last,Action.last,ih,flow,flow,Action.last,Action.last,k,s]

theorem Zero.next (h : Zero a b u v (n+1) m f) : Zero a b u v (n+1) m (diff f) := by
  intro p q l k
  obtain ⟨t,d,rfl,c⟩ := Action.split l
  have g := h _ q (show (t ++ [d+1]).length=n+1 by simp [c]) k
  rw [diff.sum,diff.sum,g.1,g.2,(h _ _ l k).1,(h _ _ l k).2]
  exact ⟨rfl,rfl⟩

theorem stable (j : Trivial (n+1) m (diff f)) (l : p.length=n) (k : q.length=m)
    (d : Digit) (i : Bool) : f (p ++ [d]) q i=f (p ++ [0]) q i := by
  have step (x : Digit) : f (p ++ [x+1]) q i=f (p ++ [x]) q i := by
    have u := j _ _ (show (p ++ [x]).length=n+1 by simp [l]) k i
    rw [diff.last] at u
    exact (show ∀x y : Digit,x-y=0 → x=y by decide) _ _ u
  have e (r : Digit → Digit) (t : ∀ i,r (i+1)=r i) :
      ∀ i,r i=r 0 := by
    intro i
    have g : ∀i : Digit,i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by decide
    rcases g i with rfl|rfl|rfl|rfl|rfl
    · rfl
    · exact t 0
    · exact (t 1).trans (t 0)
    · exact ((t 2).trans (t 1)).trans (t 0)
    exact (((t 3).trans (t 2)).trans (t 1)).trans (t 0)
  exact e (fun d => f (p ++ [d]) q i) step d

def sectionAt (f : Weight Digit) : Weight Digit := fun p => f (p ++ [0])

theorem reduce (a b : Tape) (j : Trivial (n+1) m (diff f))
    (l : p.length=n) (k : q.length=m) (d : Digit) (w : Word) :
    flow a b f (p ++ [d]) q w=flow a b (sectionAt f) p q w := by
  induction w generalizing p q d with
  | nil => rfl
  | cons i w ih =>
    rw [flow,flow,Action.last,stable j l k,ih (by rw [Action.length,l]) (by rw [Action.length,k])]
    rfl

theorem Rigid.lift (h : Rigid a b u v n m) (z : Zero a b u v (n+1) m f)
    (j : Trivial (n+1) m (diff f)) : Trivial (n+1) m f := by
  have s : Zero a b u v n m (sectionAt f) := by
    intro p q l k
    rw [←reduce a b j l k 0,←reduce a b j l k 0]
    exact z _ _ (by simp [l]) k
  intro p q l k i
  obtain ⟨t,d,rfl,c⟩ := Action.split l
  rw [stable j c k]
  exact h _ s _ _ c k i

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Subst
