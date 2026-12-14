import Rule30.TransitCocycle
import Rule30.TransitOrbit

/-!
Transitivity of one-sided exterior prefixes implies transitivity of
the entire action table. The same exterior seed can realize every
action while visiting a specified exterior neighborhood at readout.
-/
namespace Rule30.Transit
open Arithmetic

private structure Law (D : Domain) (m : Nat) (F : X → Test) : Prop where
  localAt : ∀ b, Local D (fun x => F x b)
  step : ∀ x b, F (next x) b = F x (key x :: b)
  eqv : ∀ x u v, Equivalent m u v → F x u = F x v

variable {D : Domain} {m : Nat} {F : X → Test}

private theorem Law.change (a : Law D m F) (s : Signal) :
    Law D m (fun x => diff s (F x)) where
  localAt w := (a.localAt w).xor (a.localAt (w++[s]))
  step x w := by dsimp [diff]; rw [a.step,a.step]
  eqv x u v h := by dsimp [diff]; rw [a.eqv x u v h,a.eqv x _ _ (h.append [s])]

private theorem Law.diffs (a : Law D m F) (z : Word) :
    Law D m (fun x => differences z (F x)) := by
  induction z with
  | nil => exact a
  | cons s z ih => exact ih.change s

private theorem Law.lower (a : Law D m F) (tr : Transitive) (d : Dense D)
    (r : Invariant D)
    (u : ∀ s x, D x → ∀ w, diff s (F x) w = diff s (F x) []) :
    ∀ x, D x → ∀ w, F x w = F x [] := by
  obtain ⟨y,_,dy⟩ := d 0 zero
  let g := fun s => diff s (F y) []
  have val (s : Signal) (x : X) (dx : D x) : diff s (F x) [] = g s := by
    have fixed : ∀ x, D x → diff s (F (next x)) [] = diff s (F x) [] :=
      fun x ex => ((a.change s).step x []).trans (u _ _ ex _)
    exact ((a.change s).localAt []).constant tr r fixed dx dy
  have c : Color g := by
    refine ⟨D,fun x => F x [],d,r,a.localAt [],?_⟩
    intro x dx
    dsimp only
    rw [a.step, Bool.xor_comm]
    exact val _ x dx
  have same : g (true,false) = g (true,true) := by
    change (F y [] ^^ F y [(true,false)]) = (F y [] ^^ F y [(true,true)])
    rw [a.eqv _ _ _ (equivalentKey m)]
  intro x dx w
  have eq (s : Signal) (v : Word) : F x (v++[s]) = F x v := by
    have zero := (u s x dx v).trans ((val s x dx).trans (c.trivial tr same s))
    exact (show ∀ a b : Bool, (a ^^ b)=false → b=a by decide) _ _ zero
  have law (w v : Word) : F x (v++w) = F x v := by
    induction w generalizing v with
    | nil => simp
    | cons s w ih =>
      rw [show v++s::w = (v++[s])++w by simp,ih,eq]
  exact law w []

private theorem Law.constant (a : Law D m F) (tr : Transitive) (d : Dense D)
    (r : Invariant D) : ∀ x, D x → ∀ w, F x w = F x [] := by
  let k := 2^(table m).length
  have result (n : Nat) (z : Word) (len : k ≤ z.length+n) :
      ∀ x, D x → ∀ w, differences z (F x) w = differences z (F x) [] := by
    induction n generalizing z with
    | zero =>
      intro x _ w
      have e : Uses (table m) (F x) := fun u v h => a.eqv x _ _ ((same_table m u v).mp h)
      have kill := (tri_table m).kill e z len
      exact (kill w).trans (kill []).symm
    | succ n ih =>
      apply (a.diffs z).lower tr d r
      intro s
      exact ih (s::z) (by rw [List.length_cons];omega)
  exact result k [] (by simp)

/-- At each regular exterior, either every action reaches the target,
or no time visits the target. -/
theorem uniform_visit (tr : Transitive) {T : Domain} (o : IsOpen T) (m : Nat)
    (x : X) (a : Regular T m x) (w : Word) : visit T m x w = visit T m x [] := by
  have h : Law (Regular T m) m (visit T m) :=
    ⟨regular_local T m, visit_shift T m, fun y _ _ u => visit_equiv T y u⟩
  exact h.constant tr (regular_dense o _) (regular_invariant _ _) x a w

/-- All actions occur on one orbit, and each occurrence can be chosen
inside the specified target. The successful initial exteriors are dense. -/
theorem dense_actions (tr : Transitive) {T : Domain} (o : IsOpen T) {x : X} (d : T x)
    (m : Nat) : Dense (fun y => ∀ w, Hit T m y w) := by
  intro n a
  obtain ⟨j,q⟩ := o x d
  obtain ⟨y,t,h,k⟩ := tr n j a x
  obtain ⟨z,p,r⟩ := regular_dense o m (n+j+2*t) y
  have target : T (steps z t) :=
    q _ (Near.trans k (Near.steps (Near.mono p (by omega))))
  have e : visit T m z (path z t) = true := visit_iff.mpr ⟨t,target, Equivalent.refl _ _⟩
  refine ⟨z,Near.trans h (Near.mono p (by omega)),fun w => visit_iff.mp ?_⟩
  rw [uniform_visit tr o m z r w, ← uniform_visit tr o m z r (path z t),e]

def Coverage : Prop :=
  ∀ m, ∃ x, ∀ w, ∃ t, Equivalent m (path x t) w

theorem Transitive.coverage (tr : Transitive) : Coverage := by
  intro m
  have h : IsOpen (fun _ => True) := fun _ _ => ⟨0,fun _ _ => trivial⟩
  obtain ⟨x,_,a⟩ := dense_actions tr h (x:=zero) trivial m 0 zero
  refine ⟨x,fun w => ?_⟩
  obtain ⟨t,_,u⟩ := a w
  exact ⟨t,u⟩

end Rule30.Transit
