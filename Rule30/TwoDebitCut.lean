import Rule30.TwoFiveFourth

/-!
Sharp state requirement for k successive modular debits of a
little-endian word in a single scan. At a cut the continuation sees
only the retained label and remaining literals. Extra memory lanes,
repeated input or data-dependent timing are outside this model.
-/
namespace Rule30.Two.DebitCut
set_option Elab.async false

/-- The bit of weight m in x−j, taking the difference modulo 2m. -/
def high (m x j : Nat) := decide (m≤(x+2*m-j%(2*m))%(2*m))

theorem borrow {m x j : Nat} (lo : x<m) (small : j<m) :
    high m x j=decide (x<j) := by
  rw [high,Nat.mod_eq_of_lt (show j<2*m by omega)]
  by_cases b : x<j
  · rw [Nat.mod_eq_of_lt (by omega),decide_eq_true b,decide_eq_true (by omega)]
  rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega),
    decide_eq_false b,decide_eq_false (by omega)]

/-- A zero next digit suffices to distinguish all smaller prefixes. -/
def Correct (m k : Nat) {σ : Type} (store : Nat → σ) (see : σ → Nat → Bool) :=
  ∀ x<m, ∀ j, 0<j → j≤k → see (store x) j=high m x j

variable {m k s : Nat} {σ : Type} {store : Nat → σ} {see : σ → Nat → Bool}

theorem distinguish (h : Correct m k store see) (room : k<m)
    {x y : Nat} (lt : x<y) (le : y≤k) : store x≠store y := by
  intro same
  have p := h x (by omega) y (by omega) le
  have q := h y (by omega) y (by omega) le
  rw [same,q,borrow (by omega) (by omega),borrow (by omega) (by omega),
    decide_eq_true lt,decide_eq_false (by omega)] at p
  contradiction

private theorem cover (f : Nat → Nat) (u : List Nat) (n : Nat)
    (h : ∀ i<n, f i∈u) (g : ∀ i j, i<j → j<n → f i≠f j) : n≤u.length := by
  induction n generalizing u with
  | zero => omega
  | succ n ih =>
    have a := h n (by omega)
    have b : n≤(u.erase (f n)).length := by
      refine ih _ ?_ (fun i j l r => g i j l (by omega))
      intro i lt
      rw [List.mem_erase_of_ne (g i n lt (by omega))]
      exact h i (by omega)
    rw [List.length_erase_of_mem a] at b
    have p : 0<u.length := List.length_pos_of_mem a
    omega

theorem necessary {f : Nat → Fin s} {read : Fin s → Nat → Bool}
    (h : Correct m k f read) (room : k<m) : k+1≤s := by
  have b := cover (fun i => (f i).val) (List.range s) (k+1)
    (fun i _ => List.mem_range.mpr (f i).isLt)
    (fun _ _ l g e => distinguish h room l (by omega) (Fin.ext e))
  rwa [List.length_range] at b

def keep (k x : Nat) : Fin (k+1) := ⟨min x k,by omega⟩

theorem sufficient (m k : Nat) (room : k<m) :
    Correct m k (keep k) (fun q j => decide (q.val<j)) := by
  intro x l j _ a
  rw [borrow l (by omega)]
  simp only [keep]
  rw [Bool.eq_iff_iff,decide_eq_true_eq,decide_eq_true_eq]
  omega

/-- Update the state from the next literal. No intermediate
differences or additional input digits are supplied. -/
def feed (m : Nat) (q : Fin (k+1)) (d : Bool) :=
  keep k (q.val+m*d.toNat)

theorem advance (m k x : Nat) (d : Bool) :
    feed m (keep k x) d=keep k (x+m*d.toNat) := by
  apply Fin.ext
  simp only [feed,keep]
  omega

def output (m : Nat) (q : Fin (k+1)) (d : Bool) (j : Nat) :=
  high m (q.val+m*d.toNat) j

theorem writes {x j : Nat} (lo : x<m) (le : j≤k) (d : Bool) :
    output m (keep k x) d j=high m (x+m*d.toNat) j := by
  by_cases l : x≤k
  · rw [output,keep]
    simp only [Nat.min_eq_left l]
  have e (r : Nat) (a : j≤r) (b : r<m) : high m (r+m*d.toNat) j=d := by
    rw [high,Nat.mod_eq_of_lt (show j<2*m by omega)]
    cases d with
    | false =>
      apply decide_eq_false
      rw [Bool.toNat_false,Nat.mul_zero,Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
      omega
    | true =>
      apply decide_eq_true
      rw [Bool.toNat_true,Nat.mul_one,Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
      omega
  rw [output,show (keep k x).val=k from Nat.min_eq_right (by omega),e k le (by omega),
    e x (by omega) lo]

theorem no_fifth {f : Nat → Fin 5} {read : Fin 5 → Nat → Bool}
    (h : Correct 8 5 f read) : False := by
  have := necessary h (by decide)
  omega

end Rule30.Two.DebitCut
