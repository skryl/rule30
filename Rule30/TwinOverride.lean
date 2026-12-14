import Rule30.TwinCompare

/-!
One repaired comparison bit can change every subsequent prefix result,
leaving all other cells at the intervening tick untouched.
-/
namespace Rule30.Twin
open RingScan

variable (a b : Tape) {n k j : Nat}

theorem single_change (h : k<n) (z : Bool) :
    let p := compare a b
    let x := atTime (seed p n true) (date₂ n)
    edit₂ (choose p (replace (same a b) k z)) n x=replace x (index k+26) z := by
  let p := compare a b
  let x := atTime (seed p n true) (date₂ n)
  let d := replace (same a b) k z
  change edit₂ (choose p d) n x=replace x (index k+26) z
  funext i
  have mk := site h (show 26<42 by decide)
  by_cases u : i<7 ∨ width n≤i
  · rw [edit₂,if_pos u,replace,if_neg (by unfold index at *;omega)]
  obtain ⟨l,r,hl,hr,rfl⟩ := inside u
  have q := stored a b hl
  have e : x (index l+7)=(choose p d l).second := q.2.2.2.2.1
  have f : x (index l+26)=same a b l := q.2.2.2.2.2
  rw [edit_second _ _ hl hr,later,replace]
  by_cases m : r=7
  · subst r;rw [if_pos rfl,if_neg (by unfold index;omega),e]
  rw [if_neg m]
  by_cases t : r=26
  · subst r
    rw [if_pos rfl,f]
    change replace (same a b) k z l=_
    rw [replace]
    by_cases s : l=k
    · subst l;rw [if_pos rfl,if_pos rfl]
    rw [if_neg s,if_neg (by unfold index;omega)]
  rw [if_neg t,if_neg (by unfold index;omega)]

theorem override (h : k<n) (u : j<n) (z : Bool) :
    let x := seed (compare a b) n true
    atTime (replace (atTime x (date₂ n)) (index k+26) z)
      (date₃ n-date₂ n) (index j+41)=true ↔
    ∀ i≤j,replace (same a b) k z i=true := by
  dsimp only
  rw [← single_change _ _ h,choose_value _ _ _ u,arbitrary]
  exact ⟨fun f _ e => f _ (by omega),fun f _ e => f _ (by omega)⟩

theorem repaired (h : k<n) (diff : a k≠b k)
    (only : ∀ i<n,i≠k → a i=b i) :
    let x := seed (compare a b) n true
    let y := atTime x (date₂ n)
    y (index k+26)=false ∧
    ∀ j,k≤j → j<n →
      atTime x (date₃ n) (index j+41)=false ∧
      atTime (replace y (index k+26) true) (date₃ n-date₂ n) (index j+41)=true := by
  refine ⟨?_,?_⟩
  · rw [(stored a b h).2.2.2.2.2]
    unfold same
    cases x : a k <;> cases y : b k <;> first | rfl | exact False.elim (diff (x.trans y.symm))
  intro j l u
  refine ⟨Bool.eq_false_iff.mpr (fun e => diff ((equality a b u).mp e k l)),?_⟩
  apply (override a b h u true).mpr
  intro i e
  rw [replace]
  split
  · rfl
  next r =>
    rw [same,only i (by omega) r]
    simp

end Rule30.Twin
