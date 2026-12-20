import Rule30.BobbinLogicReturnSubstWeight

/-! The orbit of histories reached after whole substitution images is
already closed under each constituent symbol. No prescribed final
phase or transparency of the decoder is needed. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Subst
open Action (act below rep)
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false

def replace (u v : Word) (w : Word) := w.flatMap (fun i => if i then v else u)

theorem replace.append (u v x y : Word) :
    replace u v (x ++ y)=replace u v x ++ replace u v y := List.flatMap_append

theorem replace.one (u v : Word) (i : Bool) :
    replace u v [i]=if i then v else u := by simp [replace]

def Reach (a b : Tape) (u v : Word) (s t : Tape) :=
  ∃w,act (expand a b (replace u v w)) s=t

variable {a b p q s t : Tape} {u v : Word} {i : Bool}

theorem Reach.self (a b : Tape) (u v : Word) (s : Tape) : Reach a b u v s s :=
  ⟨[],Action.none _⟩

theorem Reach.length (r : Reach a b u v s t) : t.length=s.length := by
  obtain ⟨_,rfl⟩ := r
  exact Action.length _ _

theorem Reach.step (r : Reach a b u v s t) (w : Word) :
    Reach a b u v s (act (expand a b (replace u v w)) t) := by
  obtain ⟨j,rfl⟩ := r
  exact ⟨j ++ w,by rw [replace.append,append,Action.append]⟩

theorem restore {P : Tape → Prop} {x : Tape} (h : ∀t,P t → P (act x t)) (t : Tape) :
    P (act x t) ↔ P t := by
  have g (n : Nat) (q : Tape) (e : P q) : P (act (rep x n) q) := by
    induction n with
    | zero => rw [rep,Action.none];exact e
    | succ n ih => rw [rep.back,Action.append];exact h _ ih
  constructor
  · intro r
    have v := g (5^t.length-1) _ r
    rw [←Action.append,show rep x (5^t.length-1)=Action.inv t.length x from rfl,
      (Action.inverse _ _ _ rfl).1] at v
    exact v
  exact h _

theorem Reach.whole (a b : Tape) (u v : Word) (s t : Tape) (w : Word) :
    Reach a b u v s (act (expand a b (replace u v w)) t) ↔ Reach a b u v s t :=
  restore (fun _ e => e.step w) _

noncomputable def flag (a b : Tape) (u v : Word) (s t : Tape) : Digit := by
  classical
  exact if Reach a b u v s t then 1 else 0

theorem flag.iff : flag a b u v s t=1 ↔ Reach a b u v s t := by
  classical
  unfold flag
  split
  · exact iff_of_true rfl (by assumption)
  exact iff_of_false (by decide) (by assumption)

theorem flag.whole (a b : Tape) (u v : Word) (s t : Tape) (w : Word) :
    flag a b u v s (act (expand a b (replace u v w)) t)=flag a b u v s t := by
  classical
  simp only [flag,Reach.whole]

noncomputable def edge (a b : Tape) (u v : Word) (s : Tape) : Weight Digit :=
  fun t _ i => flag a b u v s (act (letter a b i) t)-flag a b u v s t

theorem path (a b : Tape) (u v : Word) (s t y : Tape) (w : Word) :
    flow a b (edge a b u v s) t y w=flag a b u v s (act (expand a b w) t)-flag a b u v s t := by
  induction w generalizing t y with
  | nil =>
    change 0=flag a b u v s (act [] t)-flag a b u v s t
    rw [Action.none,show ∀z : Digit,z-z=0 by decide]
  | cons i w ih =>
    have c (x y z : Digit) : y-x+(z-y)=z-x := by decide +revert
    rw [flow,ih,cons,Action.append,edge,c]

theorem Reach.letter (h : Separates u v) (a b s t : Tape) (i : Bool) :
    Reach a b u v s (act (Subst.letter a b i) t) ↔ Reach a b u v s t := by
  have z : Zero a b u v t.length 0 (edge a b u v s) := by
    intro x y _ _
    have g (i : Bool) : flow a b (edge a b u v s) x y (if i then v else u)=0 := by
      rw [←replace.one,path,flag.whole,show ∀z : Digit,z-z=0 by decide]
    exact ⟨g false,g true⟩
  have q := rigid h a b _ _ _ z _ [] rfl rfl i
  rw [edge] at q
  rw [←flag.iff,←flag.iff,(show ∀x y : Digit,x-y=0 → x=y by decide) _ _ q]

theorem Reach.part (h : Separates u v) (a b s t : Tape) (w : Word) :
    Reach a b u v s (act (expand a b w) t) ↔ Reach a b u v s t := by
  induction w generalizing t with
  | nil =>
    change Reach _ _ _ _ _ (act [] t) ↔ _
    rw [Action.none]
  | cons i w ih => rw [cons,Action.append,ih,Reach.letter h]

theorem Reach.previous (r : Reach a b u v s t) (h : Separates u v) (w : Word) :
    ∃p,Reach a b u v s p ∧ act (expand a b w) p=t := by
  let x := expand a b w
  let p := act (Action.inv t.length x) t
  have e : act x p=t := by
    rw [show p=act (Action.inv t.length x) t from rfl,←Action.append]
    exact (Action.inverse _ _ _ rfl).2
  exact ⟨p,(Reach.part h a b s p w).mp (by rw [e];exact r),e⟩

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Subst
