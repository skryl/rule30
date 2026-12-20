import Rule30.BobbinLogicReel

/-! An obstruction to inverting binary substitutions under a fixed
phase history. The cursor of each sweep is additive modulo five once
the preceding ones are transparent. An invertible count matrix modulo
five therefore forces both constituent words to be transparent too. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Subst
open Action (act below shift)
open Drift (Sends)
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false

def expand (a b : Tape) (w : Word) := w.flatMap (fun d => if d then b else a)

def degree (w : Word) (x y : Digit) := phase (w.count false)*x + phase (w.count true)*y

def Independent (u v : Word) :=
  phase (u.count false) * phase (v.count true) ≠ phase (u.count true) * phase (v.count false)

def Separates (u v : Word) :=
  ∀ x y,degree u x y=0 → degree v x y=0 → x=0 ∧ y=0

variable {a b c d s t : Tape} {u v : Word}

private theorem eliminate (a b c d x y : Digit)
    (e : a*d≠b*c) (f : a*x+b*y=0) (g : c*x+d*y=0) : x=0 := by
  have m (d a b x y : Digit) :
      d*(a*x+b*y)=a*d*x+b*d*y := by
    have h (x y z : Digit) : x*(y+z)=x*y+x*z := by decide +revert
    have k (x y z : Digit) : x*(y*z)=y*x*z := by decide +revert
    rw [h,k,k d b]
  have l := congrArg (fun z => d*z) f
  have r := congrArg (fun z => b*z) g
  change d*(a*x+b*y)=d*0 at l
  change b*(c*x+d*y)=b*0 at r
  have z (a : Digit) : a*0=0 := by decide +revert
  have comm (a b : Digit) : a*b=b*a := by decide +revert
  rw [m,z] at l
  rw [m,z,comm d b,comm c b] at r
  have cancel (i j k : Digit) : i+k=j+k → i=j := by decide +revert
  have mul (i j x : Digit) : i≠j → i*x=j*x → x=0 := by decide +revert
  exact mul _ _ _ e (cancel _ _ _ (l.trans r.symm))

theorem Independent.separates (e : Independent u v) : Separates u v := by
  intro x y l r
  have comm (a b : Digit) : a+b=b+a := by decide +revert
  constructor
  · exact eliminate _ _ _ _ x y e l r
  unfold degree at l r
  rw [comm] at l r
  exact eliminate _ _ _ _ y x (Ne.symm e) l r

theorem degree.nil (x y : Digit) : degree [] x y=0 := by decide +revert

theorem degree.left (w : Word) (x y : Digit) :
    degree (false::w) x y=x+degree w x y := by
  simp only [degree,List.count_cons,show (false==false)=true from rfl,show (true==true)=true from rfl,↓reduceIte,
    show (false==true)=false from rfl,Bool.false_eq_true,Nat.add_zero,phase.add]
  rw [show ∀i x : Digit,(i+1)*x=x+i*x by decide,
    show ∀i j x : Digit,x+i+j=x+(i+j) by decide]

theorem degree.right (w : Word) (x y : Digit) :
    degree (true::w) x y=y+degree w x y := by
  simp only [degree,List.count_cons,show (false==false)=true from rfl,show (true==true)=true from rfl,↓reduceIte,
    show (true==false)=false from rfl,Bool.false_eq_true,Nat.add_zero,phase.add]
  rw [show ∀i x : Digit,(i+1)*x=x+i*x by decide,
    show ∀i j x : Digit,i+(x+j)=x+(i+j) by decide]

theorem amount (p : act a s=s) (q : act b s=s) (w : Word) :
    shift (expand a b w) s=degree w (shift a s) (shift b s) := by
  induction w with
  | nil =>
    rw [degree.nil]
    change (send 0 (below [] s)).write=0
    clear p q
    induction s with
    | nil => rfl
    | cons d t ih => exact ih
  | cons d w ih =>
    cases d
    · change shift (a ++ expand a b w) s=_
      rw [Action.shift.product,p,ih,degree.left]
    change shift (b ++ expand a b w) s=_
    rw [Action.shift.product,q,ih,degree.right]

theorem neutral (e : Separates u v) (l : act (expand a b u) s=s)
    (r : act (expand a b v) s=s) : act a s=s ∧ act b s=s := by
  generalize h : s.length=k
  induction k generalizing s with
  | zero =>
    rw [List.length_eq_zero_iff.mp h]
    exact ⟨rfl,rfl⟩
  | succ k ih =>
    obtain ⟨t,p,rfl,j⟩ := Action.split h
    rw [Action.last] at l r
    have cut (w : Tape) (x : Digit) (d : act w t ++ [p+x]=t ++ [p]) :
        act w t=t ∧ x=0 := by
      have s := List.append_inj_left d (Action.length _ _)
      rw [s] at d
      have f := List.append_cancel_left d
      exact ⟨s,(show ∀ p x : Digit,[p+x]=[p] → x=0 by decide) p x f⟩
    obtain ⟨i,u'⟩ := cut _ _ l
    obtain ⟨g,v'⟩ := cut _ _ r
    obtain ⟨q,z⟩ := ih i g j
    rw [amount q z] at u' v'
    obtain ⟨m,n⟩ := e _ _ u' v'
    have h (p : Digit) : p+0=p := by decide +revert
    rw [Action.last,Action.last,q,z,m,n,h]
    exact ⟨rfl,rfl⟩

theorem distribute (p : act a s=s) (q : act b s=s) (w : Word) :
    below (expand a b w) s=expand (below a s) (below b s) w := by
  induction w with
  | nil =>
    suffices below [] s=[] from this
    clear p q
    induction s with
    | nil => rfl
    | cons d s ih => exact ih
  | cons d w ih =>
    cases d
    · change below (a ++ expand a b w) s=_
      rw [below.product,p,ih];rfl
    change below (b ++ expand a b w) s=_
    rw [below.product,q,ih];rfl

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Subst
