import Rule30.GridProductOrigin

/-!
A lower triangular test over GF(2). We use it to bound the number of
states of a reader from its parities on different lengths of input.
-/
namespace Rule30.Grid.Product.Rank

variable {σ : Type}

def Linear (p : (σ → Bool) → Bool) : Prop :=
  ∀ u v, p (fun i => u i ^^ v i) = (p u ^^ p v)

theorem vanishes {p : (σ → Bool) → Bool} (l : Linear p) :
    p (fun _ => false) = false := by
  have e := l (fun _ => false) (fun _ => false)
  exact e.trans (Bool.xor_self _)

/-- Each row costs at least one state. The only assumptions on the
columns are additivity, the diagonal ones and the preceding zeros. -/
theorem bound (n : Nat) (pool : List σ)
    (v : Nat → σ → Bool) (p : Nat → (σ → Bool) → Bool)
    (supported : ∀ j, j<n → ∀ q, q∉pool → v j q=false)
    (lin : ∀ i, Linear (p i))
    (one : ∀ i, i<n → p i (v i)=true)
    (zero : ∀ i, i<n → ∀ j, j<i → p i (v j)=false) : n≤pool.length := by
  classical
  induction n generalizing pool v p with
  | zero => omega
  | succ n ih =>
    have pivot : ∃ q, v 0 q=true := by
      apply Classical.byContradiction
      intro e
      have h : v 0 = fun _ => false := by
        funext q
        exact Bool.eq_false_iff.mpr (fun g => e ⟨q,g⟩)
      have g := one 0 (by omega)
      rw [h,vanishes (lin 0)] at g
      cases g
    obtain ⟨q,u⟩ := pivot
    have member : q ∈ pool := by
      apply Classical.byContradiction
      intro a
      rw [supported 0 (by omega) q a] at u
      cases u
    let w : Nat → σ → Bool := fun j s =>
      v (j+1) s ^^ (v (j+1) q && v 0 s)
    have unchanged (i j : Nat) (g : i<n) :
        p (i+1) (w j)=p (i+1) (v (j+1)) := by
      unfold w
      rw [lin (i+1)]
      cases v (j+1) q with
      | false => simp [vanishes (lin (i+1))]
      | true => simp [zero (i+1) (by omega) 0 (by omega)]
    have reduced : n ≤ (pool.erase q).length := by
      apply ih (pool.erase q) w (fun i => p (i+1))
      · intro j g s hs
        by_cases e : s=q
        · simp [w,e,u]
        have h : s∉pool := fun t => hs ((List.mem_erase_of_ne e).mpr t)
        simp [w,supported (j+1) (by omega) s h,supported 0 (by omega) s h]
      · exact fun i => lin (i+1)
      · intro i g
        exact (unchanged i i g).trans (one (i+1) (by omega))
      · intro i g j h
        exact (unchanged i j g).trans (zero (i+1) (by omega) (j+1) (by omega))
    have pos : 0 < pool.length := List.length_pos_of_mem member
    rw [List.length_erase_of_mem member] at reduced
    omega

end Rule30.Grid.Product.Rank
