import Rule30.TransitOdd

/-!
A superharmonic function on the tree formed by adjoining bits is
constant if it is locally readable on a dense open set and takes
values in the natural numbers. This bypasses measure assumptions
on the boundary of that set.
-/
namespace Rule30.Transit.Cuts

def Read (D : Domain) (g : X → Nat) :=
  ∀ x, D x → ∃ n, ∀ y, Near n x y → D y ∧ g y = g x

variable {D : Domain} {g : X → Nat}

theorem Read.isOpen (l : Read D g) : IsOpen D := by
  intro x h
  obtain ⟨n,v⟩ := l x h
  exact ⟨n,fun y e => (v y e).1⟩

private theorem minimum (d : Dense D) (g : X → Nat) :
    ∃ c, (∀ x, D x → c ≤ g x) ∧ ∃ x, D x ∧ g x = c := by
  obtain ⟨x,_,h⟩ := d 0 zero
  have reduce (n : Nat) (y : X) (v : D y) (e : g y = n) :
      ∃ c, (∀ x, D x → c ≤ g x) ∧ ∃ x, D x ∧ g x = c := by
    induction n using Nat.strongRecOn generalizing y with
    | ind n ih =>
      by_cases low : ∃ z, D z ∧ g z < n
      · obtain ⟨z,dz,q⟩ := low
        exact ih _ q z dz rfl
      · exact ⟨n,fun z dz => Nat.le_of_not_lt (fun p => low ⟨z,dz,p⟩),y,v,e⟩
  exact reduce _ x h rfl

/-- Both children have the minimum whenever both are readable and
their parent has the minimum. Approximating at each step reaches any
prescribed finite prefix. -/
theorem branch_constant (d : Dense D) (l : Read D g)
    (s : ∀ x, D x → pair D x → g (cons false x) + g (cons true x) ≤ 2 * g x) :
    ∃ c, ∀ x, D x → g x = c := by
  obtain ⟨c,lo,a,da,e⟩ := minimum d g
  have find (n : Nat) (z : X) : ∃ y, Near n z y ∧ D y ∧ g y = c := by
    induction n generalizing z with
    | zero => exact ⟨a,fun _ hi => by omega,da,e⟩
    | succ n ih =>
      obtain ⟨y,h,dy,eq⟩ := ih (tail z)
      obtain ⟨m,v⟩ := l _ dy
      obtain ⟨u,k,p⟩ := pair_dense d l.isOpen (n+m) y
      have j := v u (Near.mono k (by omega))
      have sum := s u j.1 p
      have low := lo _ p.1
      have high := lo _ p.2
      have h1 : Near n (tail z) u := Near.trans h (Near.mono k (by omega))
      refine ⟨cons (z.val 0) u,?_,?_⟩
      · simpa only [cons_tail] using Near.cons (z.val 0) h1
      · cases z.val 0
        · exact ⟨p.1,by omega⟩
        · exact ⟨p.2,by omega⟩
  refine ⟨c,fun x dx => ?_⟩
  obtain ⟨n,p⟩ := l _ dx
  obtain ⟨z,k,_,q⟩ := find n x
  exact (p z k).2.symm.trans q

open Classical in
noncomputable def bit (U : Domain) (x : X) := decide (U x)

theorem bit_true {U : Domain} {x : X} : bit U x = true ↔ U x := by
  simp [bit]

theorem bit_fixed {U : Domain} (s : Invariant U) (x : X) :
    bit U (next x) = bit U x := by
  unfold bit
  exact decide_eq_decide.mpr ⟨s.prev,s _⟩

theorem bit_local (U : Domain) : Local (clear U) (bit U) := by
  rintro x ⟨n,h⟩
  refine ⟨n,fun y q => ⟨⟨n,fun z e => (h _ (Near.trans q e)).trans (h _ q).symm⟩,?_⟩⟩
  exact decide_eq_decide.mpr (h _ q)

def known : Domain := fun x => clear Split x ∧ clear (pair Split) x

theorem known_dense : Dense known :=
  (clear_dense split_open).inter (bit_local Split).isOpen (clear_dense (pair_open split_open))

theorem known_invariant : Invariant known := by
  rintro x ⟨u,v⟩
  exact ⟨clear_invariant split_invariant _ u,clear_invariant (pair_invariant split_invariant) _ v⟩

noncomputable def count (x : X) := (bit Split x).toNat + (bit (pair Split) x).toNat

theorem count_read : Read known count := by
  rintro x ⟨d,e⟩
  obtain ⟨n,p⟩ := bit_local Split _ d
  obtain ⟨m,q⟩ := bit_local (pair Split) _ e
  refine ⟨n+m,fun y k => ?_⟩
  have u := p y (Near.mono k (by omega))
  have v := q y (Near.mono k (by omega))
  exact ⟨⟨u.1,v.1⟩,by unfold count; rw [u.2,v.2]⟩

private theorem bump {U : Domain} (o : IsOpen U) (s : Invariant U)
    {x : X} (p : pair (clear U) x)
    (neq : bit U (cons false x) ≠ bit U (cons true x)) : bit Split x = true := by
  apply bit_true.mpr
  apply split_of_clear o s p
  intro same
  exact neq (decide_eq_decide.mpr same)

theorem count_bound (h : OddReturn) (x : X) (_ : known x) (p : pair known x) :
    count (cons false x) + count (cons true x) ≤ 2 * count x := by
  have a := bump split_open split_invariant (x:=x) ⟨p.1.1,p.2.1⟩
  have b := bump (pair_open split_open) (pair_invariant split_invariant) (x:=x)
    ⟨p.1.2,p.2.2⟩
  have c (u : bit Split (cons false x) = true) (v : bit Split (cons true x) = true) :
      bit (pair Split) x = true := bit_true.mpr ⟨bit_true.mp u,bit_true.mp v⟩
  have d (u : bit (pair Split) (cons false x) = true)
      (v : bit (pair Split) (cons true x) = true) : False :=
    h.not_all _ ⟨bit_true.mp u,bit_true.mp v⟩
  unfold count
  exact (show ∀ a b c d p q : Bool, (a ≠ b → p = true) → (c ≠ d → p = true) →
      (a = true → b = true → q = true) → (c = true → d = true → False) →
      a.toNat + c.toNat + (b.toNat + d.toNat) ≤ 2 * (p.toNat + q.toNat)
      by decide) _ _ _ _ _ _ a b c d

theorem count_one (h : OddReturn) (v : ¬ Transitive) (x : X) (dx : known x) :
    count x = 1 := by
  obtain ⟨c,u⟩ := branch_constant known_dense count_read (count_bound h)
  have someSplit : ∃ y, Split y := by
    apply Classical.byContradiction
    exact fun none => v (transitive_of_no_split (fun y p => none ⟨y,p⟩))
  obtain ⟨y,p⟩ := someSplit
  obtain ⟨n,q⟩ := split_open y p
  obtain ⟨z,e,dz⟩ := known_dense n y
  have up : 1 ≤ c := by
    rw [← u _ dz,count,bit_true.mpr (q z e)]
    simp
  obtain ⟨t,_,j⟩ := pair_dense known_dense count_read.isOpen 0 zero
  have low : c ≤ 1 := by
    apply Nat.le_of_not_gt
    intro gt
    have yes (r : X) (dr : known r) : pair Split r := by
      apply bit_true.mp
      have y : 1 < count r := by rwa [u _ dr]
      unfold count at y
      exact (show ∀ a b : Bool, 1 < a.toNat + b.toNat → b = true by decide) _ _ y
    exact h.not_all t ⟨yes _ j.1,yes _ j.2⟩
  rw [u _ dx]
  omega

end Rule30.Transit.Cuts
