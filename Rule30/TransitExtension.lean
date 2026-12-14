import Rule30.TransitActions

/-!
A one-bit test suffices. At each prescribed finite prefix find a finite
exterior which returns to that prefix while flipping an added bit.
The whole exterior need not have returned at the test time.
-/
namespace Rule30.Transit

/-- The next bit toggles after a return of the observed prefix. -/
def LocalFlip : Prop :=
  ∀ n (x : X), ∃ y t, Near n x y ∧ Near n x (steps y t) ∧
    (steps (cons false y) t).val 0 = true

/-- A stronger, finite-period test. -/
def ReturnFlip : Prop :=
  ∀ n (x : X), ∃ y t, Near n x y ∧ steps y t = y ∧
    (steps (cons false y) t).val 0 = true

theorem ReturnFlip.toLocal (h : ReturnFlip) : LocalFlip := by
  intro n x
  obtain ⟨y,t,p,e,u⟩ := h n x
  exact ⟨y,t,p,by rwa [e],u⟩

theorem Transitive.flip (tr : Transitive) : LocalFlip := by
  intro n x
  obtain ⟨z,t,a,b⟩ := tr (n+1) (n+1) (cons false x) (cons true x)
  have init : z = cons false (tail z) := by
    have e : false = z.val 0 := a 0 (by omega)
    rw [e,cons_tail]
  refine ⟨tail z,t,Near.tail a,?_,by rw [← init]; exact (b 0 (by omega)).symm⟩
  have eq : tail (steps z t) = steps (tail z) t := by
    clear b; induction t with
    | zero => rfl
    | succ t ih => exact congrArg next ih
  rw [← eq]
  exact Near.tail b

private theorem extendOne (f : LocalFlip) (n : Nat)
    (ih : ∀ x y : X, ∃ z t, Near n x z ∧ Near n y (steps z t))
    (x y : X) (a b : Bool) :
    ∃ z t, Near (n+1) (cons a x) z ∧ Near (n+1) (cons b y) (steps z t) := by
  obtain ⟨z,t,e,v⟩ := ih x y
  obtain ⟨u,r,h,q,w⟩ := f (n+1+2*t) z
  have front := Near.cons a (Near.trans e (Near.mono h (by omega)))
  obtain ⟨c,p⟩ := steps_cons z t
  obtain ⟨d,g⟩ := steps_cons u r
  rw [g] at w
  have r1 : d = true := by simpa [cons] using w
  subst d
  have finish (i : Bool) (eq : (i ^^ c) = b) (l : X) (hl : Near (n+1+2*t) z l) :
      Near (n+1) (cons b y) (steps (cons i l) t) := by
    have m : Near (n+1) (steps (cons i z) t) (steps (cons i l) t) :=
      Near.steps (Near.mono (Near.cons i hl) (by omega))
    rw [p,eq] at m
    exact Near.trans (Near.cons b v) m
  by_cases eq : (a ^^ c) = b
  · exact ⟨cons a u,t,front,finish a eq u h⟩
  · refine ⟨cons a u,r+t,front,?_⟩
    rw [steps_add,g]
    exact finish _ (by cases a <;> cases c <;> cases b <;> first | rfl | contradiction) _ q

theorem LocalFlip.transitive (f : LocalFlip) : Transitive := by
  have law (n : Nat) : ∀ x y : X, ∃ z t, Near n x z ∧ Near n y (steps z t) := by
    induction n with
    | zero => exact fun x _ => ⟨x,0,Near.refl _ _,fun _ hi => by omega⟩
    | succ n ih =>
      intro x y
      simpa only [cons_tail] using extendOne f n ih (tail x) (tail y) (x.val 0) (y.val 0)
  intro n m x y
  obtain ⟨z,t,e,v⟩ := law (n+m) x y
  exact ⟨z,t,Near.mono e (by omega),Near.mono v (by omega)⟩

theorem localFlip_iff : LocalFlip ↔ Transitive :=
  ⟨LocalFlip.transitive,Transitive.flip⟩

theorem ReturnFlip.coverage (h : ReturnFlip) : Coverage := h.toLocal.transitive.coverage

end Rule30.Transit
