import Rule30.TransitPhysical

/-!
A quantitative sufficient condition. Choose a Boolean function on
length-n words which distinguishes two fixed prefix cylinders. Count
the edges entering the true set when the two free bits are allowed
all four values. A lower bound proportional to 1/n for every such
function forces prefix transitivity.
-/
namespace Rule30.Transit.Boundary

open Rule30.Transit

def sum (x : X) : Nat → (X → Nat) → Nat
  | 0, f => f x
  | n+1, f => sum x n (fun y => f (cons false y)) + sum x n (fun y => f (cons true y))

theorem sum_add (x : X) (n : Nat) (f g : X → Nat) :
    sum x n (fun y => f y + g y) = sum x n f + sum x n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    rw [sum,sum,sum]
    rw [ih (fun y => f (cons false y)) (fun y => g (cons false y)),
      ih (fun y => f (cons true y)) (fun y => g (cons true y))]
    omega

theorem sum_mono (x : X) (n : Nat) {f g : X → Nat} (le : ∀ y, f y ≤ g y) :
    sum x n f ≤ sum x n g := by
  induction n generalizing f g with
  | zero => exact le x
  | succ n ih =>
    rw [sum,sum]
    exact Nat.add_le_add (ih (fun y => le (cons false y))) (ih (fun y => le (cons true y)))

theorem sum_one (x : X) (n : Nat) : sum x n (fun _ => 1) = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sum,ih,Nat.pow_succ,Nat.mul_two]

def Depends (n : Nat) (f : X → Nat) : Prop := ∀ x y, Near n x y → f x = f y

theorem extra (x : X) (n : Nat) {f : X → Nat} (h : Depends n f) :
    sum x (n+2) f = sum x n f * 4 := by
  induction n generalizing f with
  | zero =>
    simp only [sum]
    have p (y : X) : f y = f x := h _ _ (fun _ hi => by omega)
    rw [p (cons false (cons false x)),p (cons false (cons true x)),
      p (cons true (cons false x)),p (cons true (cons true x))]
    omega
  | succ n ih =>
    rw [show n+1+2=n+2+1 by omega,sum]
    conv => rhs; rw [sum]
    rw [ih (f:=fun y => f (cons false y)) (fun u v e => h _ _ (Near.cons false e)),
      ih (f:=fun y => f (cons true y)) (fun u v e => h _ _ (Near.cons true e))]
    omega

/-- Count directed edges entering the set. The sum ranges over all
length-n words and all four choices for the two remaining bits. -/
def edges (n : Nat) (f : X → Nat) :=
  sum zero (n+2) (fun x => if f x = 0 ∧ f (next x) = 1 then 1 else 0)

/-- The constant may depend on the pair of required cylinders. -/
def Expansion : Prop :=
  ∀ (r : Nat) (u v : X), ∃ (C N : Nat), ∀ n, N ≤ n → ∀ f : X → Nat,
    Depends n f → (∀ x, f x ≤ 1) →
    (∀ x, Near r u x → f x = 0) → (∀ x, Near r v x → f x = 1) →
    2^(n+2) ≤ C*(n+1)*edges n f

open Classical in
noncomputable def core (D : Domain) (n : Nat) (x : X) :=
  if (∀ y, Near n x y → D y) then 1 else 0

theorem core_ok (D : Domain) (n : Nat) : Depends n (core D n) := by
  intro x y e
  have eq : (∀ z, Near n x z → D z) ↔ ∀ z, Near n y z → D z :=
    ⟨fun h z a => h z (Near.trans e a),fun h z a => h z (Near.trans (Near.symm e) a)⟩
  unfold core
  split
  · rename_i h; rw [if_pos (eq.mp h)]
  · rename_i h; rw [if_neg (fun k => h (eq.mpr k))]

theorem core_bound (D : Domain) (n : Nat) (x : X) : core D n x ≤ 1 := by
  unfold core;split <;> omega

theorem growth {D : Domain} (s : Invariant D) (n : Nat) :
    sum zero n (core D n)*4 + edges n (core D n) ≤ sum zero (n+2) (core D (n+2)) := by
  rw [← extra zero n (core_ok D n),edges,← sum_add]
  apply sum_mono
  intro y
  have higher : (core D n y = 1 ∨ core D n (next y) = 1) → core D (n+2) y = 1 := by
    intro h
    unfold core at *
    refine if_pos (fun z e => ?_)
    rcases h with h | h
    · split at h
      · rename_i k;exact k _ (Near.mono e (by omega))
      · contradiction
    · split at h
      · rename_i k;exact s.prev (k _ (Near.next e))
      · contradiction
  have b := core_bound D n y
  split <;> omega

private theorem block {a b : Nat → Nat} {C N : Nat}
    (growth : ∀ n, a n * 4 + b n ≤ a (n+2))
    (lower : ∀ n, N ≤ n → 2^(n+2) ≤ C*(n+1)*b n)
    (n : Nat) (hn : N ≤ n) (pos : 0 < n) :
    (C*3)*a n*2^(2*n) + 2^(3*n) ≤ (C*3)*a (3*n) := by
  let K := C*(3*n)
  have law (j : Nat) (le : j ≤ n) :
      K*a n*2^(2*j)+j*2^(n+2*j) ≤ K*a (n+2*j) := by
    induction j with
    | zero => simp
    | succ j ih =>
      have q := ih (by omega)
      let r := n+2*j
      have u : 2^(r+2) ≤ K*b r :=
        Nat.le_trans (lower r (by unfold r;omega))
          (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by unfold r;omega)))
      have e := Nat.add_le_add (Nat.mul_le_mul_right 4 q) u
      have f := Nat.mul_le_mul_left K (growth r)
      rw [Nat.mul_add,← Nat.mul_assoc] at f
      rw [Nat.add_mul] at e
      have v := Nat.le_trans e f
      rw [show 2*(j+1) = 2*j+2 by omega,← Nat.add_assoc n (2*j),Nat.succ_mul j,
        Nat.pow_add 2 (2*j),Nat.pow_add 2 (n+2*j),← Nat.mul_assoc (K*a n),← Nat.mul_assoc j]
      change _ + (_ + _) ≤ _
      rw [← Nat.add_assoc]
      rw [Nat.pow_add 2 r] at v
      exact v
  have p := law n (Nat.le_refl _)
  rw [show n+2*n=3*n by omega] at p
  apply Nat.le_of_mul_le_mul_left _ pos
  rw [Nat.mul_add]
  have t : K=n*(C*3) := by unfold K;ac_rfl
  rw [t,Nat.mul_assoc n (C*3),Nat.mul_assoc n (C*3)] at p
  rw [Nat.mul_assoc n] at p
  exact p

private theorem impossible {a b : Nat → Nat} {C N : Nat}
    (growth : ∀ n, a n * 4 + b n ≤ a (n+2))
    (lower : ∀ n, N ≤ n → 2^(n+2) ≤ C*(n+1)*b n)
    (upper : ∀ n, a n ≤ 2^n) : False := by
  have build (k : Nat) : ∃ n, N ≤ n ∧ 0 < n ∧ k*2^n ≤ (C*3)*a n := by
    induction k with
    | zero => exact ⟨N+1,by omega,by omega,by simp⟩
    | succ k ih =>
      obtain ⟨n,h,p,q⟩ := ih
      refine ⟨3*n,by omega,by omega,?_⟩
      apply Nat.le_trans _ (block growth lower n h p)
      rw [Nat.succ_mul]
      apply Nat.add_le_add _ (Nat.le_refl _)
      have v := Nat.mul_le_mul_right (2^(2*n)) q
      rwa [Nat.mul_assoc,← Nat.pow_add,show n+2*n=3*n by omega] at v
  obtain ⟨n,_,_,q⟩ := build (C*3+1)
  have v := Nat.le_trans q (Nat.mul_le_mul_left (C*3) (upper n))
  exact (Nat.not_succ_le_self _) (Nat.le_of_mul_le_mul_right v (Nat.pow_pos (by decide)))

theorem Expansion.transitive (e : Expansion) : Transitive := by
  intro n m x y
  apply Classical.byContradiction
  intro bad
  let D : Domain := fun z => ∃ t, Near m y (steps z t)
  have s : Invariant D := by
    rintro z ⟨t,q⟩
    cases t with
    | zero =>
      obtain ⟨p,h,k⟩ := periodic z
      cases p with
      | zero => omega
      | succ p => exact ⟨p,by rw [steps_next,k];exact q⟩
    | succ t => exact ⟨t,by rwa [steps_next]⟩
  obtain ⟨C,N,h⟩ := e (n+m) x y
  let a := fun j => sum zero j (core D j)
  let b := fun j => edges j (core D j)
  have bound (j : Nat) : a j ≤ 2^j :=
    Nat.le_trans (sum_mono zero j (g:=fun _ => 1) (core_bound D j)) (Nat.le_of_eq (sum_one zero j))
  apply impossible (a:=a) (b:=b) (C:=C) (N:=N+n+m) (growth s) _ bound
  intro j hj
  apply h _ (by omega) _ (core_ok _ _) (core_bound _ _)
  · intro z u
    unfold core
    refine if_neg (fun q => ?_)
    obtain ⟨t,v⟩ := q _ (Near.refl _ _)
    exact bad ⟨z,t,Near.mono u (by omega),v⟩
  · intro z u
    unfold core
    refine if_pos (fun w q => ⟨0,?_⟩)
    exact Near.trans (Near.mono u (by omega)) (Near.mono q (by omega))

theorem Expansion.physical (e : Expansion) : Physical := physical_iff.mpr e.transitive

end Rule30.Transit.Boundary
