import Rule30.TransitReturnTrace

/-!
At fixed return time p, every finite exterior has an equivalent one of
length strictly less than 3^p. Any specified number of initial cells can
also be kept by adding that number to the bound. The replacement gives
the same strip operation at every tick, simultaneously for all widths.
-/
namespace Rule30.Transit.ReturnTrace
open Arithmetic Time

variable {p n m : Nat} {x y : X}

private theorem drop_tail (x : X) (n : Nat) :
    drop n (tail x) = drop (n+1) x := by
  apply Subtype.ext
  funext i
  simp [drop,tail,show n+i+1=n+1+i by omega]

private theorem drop_zero (x : X) : drop 0 x = x := by
  apply Subtype.ext
  funext i
  simp [drop]

/-- Replace the suffix starting at n by y. -/
theorem splice (h : Match p (drop n x) y)
    (r : steps x p=x) (q : steps y p=y) (s : Short y m) :
    ∃ z, Near n x z ∧ Match p x z ∧ steps z p=z ∧ Short z (n+m) := by
  induction n generalizing x with
  | zero =>
    rw [drop_zero] at h
    rw [Nat.zero_add]
    exact ⟨y,fun _ lt => by omega,h,q,s⟩
  | succ n ih =>
    rw [← drop_tail] at h
    obtain ⟨a,t,u,v,w⟩ := ih h (return_tail r)
    let z := cons (x.val 0) a
    have g : Match p (tail x) (tail z) := u
    obtain ⟨e,f⟩ := g.lift rfl r v
    refine ⟨z,?_,e,f,?_⟩
    · intro i lt
      cases i with
      | zero => rfl
      | succ i => exact t _ (by omega : i<n)
    intro i hi
    cases i with
    | zero => omega
    | succ i => exact w i (by omega)

theorem returning_suffix (r : steps x p=x) (n : Nat) :
    steps (drop n x) p = drop n x := by rw [← drop_steps,r]

theorem shorter (r : steps x p=x) (s : Short x n) :
    ∃ y, Match p x y ∧ steps y p=y ∧ Short y (3^p-1) := by
  induction n using Nat.strongRecOn generalizing x with
  | ind n ih =>
    by_cases b : n<3^p
    · exact ⟨x,Match.refl _ _,r,fun _ hi => s _ (by omega)⟩
    obtain ⟨i,j,lt,le,w⟩ := Cascade.duplicate (3^p)
      (fun i => code (drop i x) p) (fun _ => code_bound ..)
    have d : Short (drop j x) (n-j) := fun k hk => s (j+k) (by omega)
    obtain ⟨z,_,e,q,f⟩ := splice (same_code w) r (returning_suffix r j) d
    obtain ⟨y,u,v,a⟩ := ih _ (by omega) q f
    exact ⟨y,e.trans u,v,a⟩

/-- An a priori finite search bound for any prescribed positive return
time. The original exterior can have arbitrarily long finite support. -/
theorem compress (r : steps x p=x) (pos : 0<p) (n : Nat) :
    ∃ y, Near n x y ∧ steps y p=y ∧ Short y (n+(3^p-1)) ∧
      ∀ t, scan (path x t) = scan (path y t) := by
  obtain ⟨m,s⟩ := (drop n x).property
  obtain ⟨a,h,e,f⟩ := shorter (returning_suffix r n) (n:=m) s
  obtain ⟨y,l,u,v,w⟩ := splice h r e f
  exact ⟨y,l,v,w,u.forever pos r v⟩

end Rule30.Transit.ReturnTrace
