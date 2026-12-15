import Rule30.TwoAffineGrid

/-! Removing impossible entries from a finite list until no entry changes.
Any invariant preserved by a single deletion survives the whole search. -/
namespace Rule30.Two.Affine
set_option Elab.async false

namespace Prune

variable {α : Type} (f : List α → α → Bool)

def loop : Nat → List α → List α
  | 0, w => w
  | n+1, w =>
    let v := w.filter (f w)
    if v.length=w.length then w else loop n v

def solve (w : List α) := loop f w.length w

private theorem drop (u : α → Bool) (w : List α) (x : α)
    (h : x∈w) (e : u x=false) : (w.filter u).length<w.length := by
  induction w with
  | nil => simp at h
  | cons a w ih =>
    have l := List.length_filter_le u w
    cases k : u a with
    | false => simp [k];omega
    | true =>
      have d : x≠a := by intro c;rw [c,k] at e;contradiction
      have b := ih (by simpa [d] using h)
      simp [k,b]

theorem sound (n : Nat) (w : List α) (le : w.length≤n) :
    ∀ x∈loop f n w, f (loop f n w) x=true := by
  induction n generalizing w with
  | zero =>
    have h : w=[] := List.length_eq_zero_iff.mp (by omega)
    simp [loop,h]
  | succ n ih =>
    simp only [loop]
    split
    · intro x h
      cases e : f w x with
      | true => rfl
      | false => have := drop _ _ _ h e;omega
    exact ih _ (by have := List.length_filter_le (f w) w;omega)

theorem keep (p : α → Prop)
    (closed : ∀ w : List α, (∀ x, p x → x∈w) → ∀ x, p x → f w x=true)
    (n : Nat) (w : List α) (h : ∀ x, p x → x∈w) :
    ∀ x, p x → x∈loop f n w := by
  induction n generalizing w with
  | zero => exact h
  | succ n ih =>
    simp only [loop]
    split
    · exact h
    exact ih _ (fun x a => List.mem_filter.mpr ⟨h x a,closed w h x a⟩)

end Prune

end Rule30.Two.Affine
