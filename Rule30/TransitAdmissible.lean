import Rule30.TransitIntegrals
import Rule30.Controlled

/-!
Admissible toggles at cell n satisfy a recursive condition on
their Boolean differences. The constant term with respect to
the last input is unrestricted. The coefficient of that input
must itself be admissible two cells earlier.
-/
namespace Rule30.Controlled.Exact
open Arithmetic

def delta (j : Nat) (f : Test) : Test := fun x => f x ^^ f (Transit.Integrals.flip x j)

def plus (f g : Test) : Test := fun x => f x ^^ g x
def times (f g : Test) : Test := fun x => f x && g x

def Admissible : Nat → Test → Prop
  | 0, f => Small 0 f
  | 1, f => Small 1 f
  | i+2, f => Small (i+2) f ∧ Admissible i (delta (i+1) f)

variable {i j : Nat} {f g : Test}

theorem flip_put (x : Tape) (i : Nat) : Transit.Integrals.flip x i = put x i true := by
  funext j
  simp [Transit.Integrals.flip,put]

theorem fixed (x : Tape) (i : Nat) : Transit.Integrals.flip (Transit.Integrals.flip x i) i = x := by
  simp [flip_put]

theorem Admissible.small (h : Admissible i f) : Small i f := by
  match i with
  | 0 => exact h
  | 1 => exact h
  | _+2 => exact h.1

theorem small_plus (a : Small i f) (b : Small i g) : Small i (plus f g) := by
  intro x y e
  rw [plus,plus,a _ _ e,b _ _ e]

theorem small_same (a : Small i f) (le : i ≤ j) (x : Tape) : f (Transit.Integrals.flip x j) = f x := by
  rw [flip_put,a.put_eq _ _ le]

theorem delta_zero (a : Small i f) : delta i f = fun _ => false := by
  funext x
  simp [delta,small_same a (Nat.le_refl i)]

theorem zero (i : Nat) : Admissible i (fun _ => false) := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    match i with
    | 0 => exact fun _ _ _ => rfl
    | 1 => exact fun _ _ _ => rfl
    | i+2 => exact ⟨fun _ _ _ => rfl,ih i (by omega)⟩

theorem no_last (a : Small i f) : Admissible (i+1) f := by
  cases i with
  | zero => exact a.mono (by omega)
  | succ i =>
    refine ⟨a.mono (by omega),?_⟩
    rw [delta_zero a]
    exact zero _

theorem Admissible.top (h : Admissible i f) :
    Admissible (i+2) (times (bit (i+1)) f) := by
  refine ⟨(bit_small (by omega)).both (h.small.mono (by omega)),?_⟩
  have e : delta (i+1) (times (bit (i+1)) f) = f := by
    funext x
    rw [delta,times,times,small_same h.small (by omega)]
    simp only [bit,Transit.Integrals.flip,if_pos rfl]
    cases x (i+1) <;> cases f x <;> rfl
  rwa [e]

theorem drop_last (a : Small (i+1) f) (same : ∀ x, f x = f (Transit.Integrals.flip x i)) :
    Small i f := by
  intro x y e
  by_cases k : x i = y i
  · exact a _ _ (fun j hj => by
      by_cases p : j = i
      · subst j;exact k
      exact e _ (by omega))
  rw [same x]
  apply a
  intro j hj
  by_cases p : j = i
  · subst j
    simp [Transit.Integrals.flip]
    exact (show ∀ a b : Bool, a ≠ b → a = !b by decide) _ _ k
  simpa [Transit.Integrals.flip,p] using e j (by omega)

theorem small_delta (a : Small (i+1) f) : Small i (delta i f) := by
  apply drop_last
  · intro x y e
    rw [delta,delta,a x y e,a (Transit.Integrals.flip x i) (Transit.Integrals.flip y i) (fun j hj => by simp [Transit.Integrals.flip,e _ hj])]
  · intro x
    rw [delta,delta,fixed,Bool.xor_comm]

theorem lower (a : Small (i+1) f) (b : Small (i+1) g) (h : delta i f = delta i g) :
    Small i (plus f g) := by
  apply drop_last (small_plus a b)
  intro x
  have e := congrFun h x
  unfold delta at e
  exact (show ∀ a b c d : Bool, (a ^^ b) = (c ^^ d) →
    (a ^^ c) = (b ^^ d) by decide) _ _ _ _ e

theorem small_after {u : Transform} (s : Small i f) (a : Unitriangular u) :
    Small i (f ∘ u) := fun _ _ e => s _ _ (a.preserve e)

theorem flip_under {u : Transform} (a : Unitriangular u) (x : Tape) (i : Nat) :
    Agree (i+1) (u (Transit.Integrals.flip x i)) (Transit.Integrals.flip (u x) i) := by
  intro j hj
  have b := Transit.Integrals.before x i
  by_cases eq : j=i
  · subst j
    have p := a _ _ _ b
    simp only [Transit.Integrals.flip,if_pos rfl] at p ⊢
    exact (show ∀ a b c : Bool, (a ^^ b) = (c ^^ !c) → b = !a by decide) _ _ _ p
  rw [← a.preserve b j (by omega)]
  simp [Transit.Integrals.flip,eq]

theorem Admissible.after {u : Transform} (h : Admissible i f) (a : Unitriangular u) :
    Admissible i (f ∘ u) := by
  induction i using Nat.strongRecOn generalizing f with
  | ind i ih =>
    have s := small_after h.small a
    match i with
    | 0 => exact s
    | 1 => exact s
    | i+2 =>
      refine ⟨s,?_⟩
      have e : delta (i+1) (f ∘ u) = delta (i+1) f ∘ u := by
        funext x
        simp only [delta,Function.comp_apply,h.small _ _ (flip_under a x (i+1))]
      rw [e]
      exact ih i (by omega) h.2

end Rule30.Controlled.Exact
