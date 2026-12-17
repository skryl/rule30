import Rule30.GridFeedbackLocal

/-!
A diagnostic changes only the old result. Two ticks later it
changes the bit at site 3 unconditionally. This bit determines
whether the new lateral input is used at site 2. It can also
switch the new register's dependence on its own value.
-/
namespace Rule30.Grid.Feedback
open Logic (awake twoLink)
open DelayWord (replace)

def invert (x : Row) (i : Int) := replace x i (!x i)

def localUse (x : Row) := step x 2 ^^ step (invert x 2) 2
def reuse (x : Row) := run x 2 1 ^^ run (invert x 1) 2 1

theorem local_test (x : Row) : localUse x= !x 3 := by
  change ((x 1 ^^ (x 2 || x 3)) ^^
    (invert x 2 1 ^^ (invert x 2 2 || invert x 2 3)))=_
  simp only [invert,replace,if_neg (show (1:Int)≠2 by decide),if_pos rfl,
    if_neg (show (3:Int)≠2 by decide)]
  exact (show ∀ a b c : Bool,((a ^^ (b || c)) ^^ (a ^^ (!b || c)))= !c by decide) _ _ _

theorem reuse_test (x : Row) : reuse x=awake x := by
  rw [reuse,register,register,update,update]
  have e : awake (invert x 1)=awake x := by simp [awake,invert,replace]
  rw [e]
  simp only [invert,replace,if_neg (show (-1:Int)≠1 by decide),if_pos rfl,
    if_neg (show (0:Int)≠1 by decide)]
  exact (show ∀ a b c d : Bool,
    ((a ^^ (d && (c ^^ !b))) ^^ (a ^^ (d && (!c ^^ !b))))=d by decide) _ _ _ _

theorem controls (x : Row) :
    let y := run x 2
    let z := run (invert x 1) 2
    (y 1 ^^ z 1)=awake x ∧ z 3= !y 3 ∧
      localUse y= !(x 1 ^^ left x) ∧ localUse z= !localUse y ∧
      (reuse y ^^ reuse z)= !(x 0 ^^ right x) := by
  let t := invert x 1
  have g : left t=left x := by simp [left,t,invert,replace]
  have h : right t=right x := by simp [right,left,t,invert,replace]
  have a : t 1= !x 1 := by simp [t,invert,replace]
  have b : t 0=x 0 := by simp [t,invert,replace]
  have c : run t 2 3= !run x 2 3 := by
    rw [carried,carried,g,a]
    exact (show ∀ a b : Bool,(!a ^^ b)= !(a ^^ b) by decide) _ _
  refine ⟨reuse_test x,c,?_,?_,?_⟩
  · rw [local_test,carried]
  · change localUse (run t 2)=_
    rw [local_test,local_test,c]
  change (reuse (run x 2) ^^ reuse (run t 2))=_
  rw [reuse_test,reuse_test,control,control,enable,enable,g,h,a,b]
  exact (show ∀ u v w : Bool,
    (((u ^^ v) || w) ^^ ((!u ^^ v) || w))= !w by decide) _ _ _

/-- The same orbit can be compared with another ordinary orbit
whose latest changed input has just reached site 0. -/
theorem toggle {x y : Row} (d : Rightmost x y 0) :
    x 1=y 1 ∧ run x 2 3=run y 2 3 ∧ run x 2 2≠run y 2 2 ∧
      (reuse (run x 2) ^^ reuse (run y 2))= !(x 1 ^^ left x) := by
  have e : Rightmost (run x 2) (run y 2) 2 := d.after 2
  refine ⟨d.2 _ (by decide),e.2 _ (by decide),e.1,?_⟩
  rw [reuse_test,reuse_test,awake,awake,←e.2 3 (by decide),carried]
  exact (show ∀ a b c : Bool,a≠b → ((a || c) ^^ (b || c))= !c by decide) _ _ _ e.1

theorem target {x y : Row} (d : Rightmost x y (-1)) :
    x 1=y 1 ∧ run x 2 1≠run y 2 1 ∧ run x 2 2=run y 2 2 ∧
      run x 2 3=run y 2 3 ∧ reuse (run x 2)=reuse (run y 2) := by
  have e : Rightmost (run x 2) (run y 2) 1 := d.after 2
  refine ⟨d.2 _ (by decide),e.1,e.2 _ (by decide),e.2 _ (by decide),?_⟩
  rw [reuse_test,reuse_test,awake,awake,e.2 _ (by decide),e.2 _ (by decide)]

end Rule30.Grid.Feedback
