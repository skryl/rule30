import Rule30.TransitBranch

/-!
Two independent obstructions characterize transitivity. The first
is a prefix with only even return times. The second is an invariant
label whose value and the values at both one-bit extensions sum to
two. The label can be required to be readable on a dense open set.
-/
namespace Rule30.Transit.Cuts

def BranchLabel : Prop :=
  ∃ (D : Domain) (e : X → Bool), Dense D ∧ Invariant D ∧ Local D e ∧
    (∀ x, D x → e (next x) = e x) ∧
    ∀ x, D x → pair D x →
      (e x).toNat + (e (cons false x)).toNat + (e (cons true x)).toNat = 2

theorem split_law (h : OddReturn) (v : ¬ Transitive) (x : X)
    (d : known x) (p : pair known x) :
    (bit Split x).toNat + (bit Split (cons false x)).toNat +
      (bit Split (cons true x)).toNat = 2 := by
  have one := count_one h v x d
  have left := count_one h v _ p.1
  have right := count_one h v _ p.2
  unfold count at one left right
  have both : bit (pair Split) x = true ↔
      bit Split (cons false x) = true ∧ bit Split (cons true x) = true := by
    simp only [bit_true]
    rfl
  have notBoth (a : bit (pair Split) (cons false x) = true)
      (b : bit (pair Split) (cons true x) = true) : False :=
    h.not_all _ ⟨bit_true.mp a,bit_true.mp b⟩
  exact (show ∀ a b c d e f : Bool, a.toNat + b.toNat = 1 → c.toNat + d.toNat = 1 →
      e.toNat + f.toNat = 1 → (b = true ↔ c = true ∧ e = true) →
      (d = true → f = true → False) → a.toNat + c.toNat + e.toNat = 2 by decide)
      _ _ _ _ _ _ one left right both notBoth

theorem branch_label (h : OddReturn) (v : ¬ Transitive) : BranchLabel := by
  refine ⟨known,bit Split,known_dense,known_invariant,?_,
    fun x _ => bit_fixed split_invariant x,split_law h v⟩
  intro x d
  obtain ⟨n,p⟩ := count_read.isOpen _ d
  obtain ⟨m,q⟩ := bit_local Split _ d.1
  exact ⟨n+m,fun y k => ⟨p _ (Near.mono k (by omega)),(q _ (Near.mono k (by omega))).2⟩⟩

theorem no_branch_label (tr : Transitive) : ¬ BranchLabel := by
  rintro ⟨D,e,d,s,l,u,p⟩
  obtain ⟨x,_,dx,q⟩ := d.inter l.isOpen (pair_dense d l.isOpen) 0 zero
  have w := p x dx q
  rw [l.constant tr s u q.1 dx,l.constant tr s u q.2 dx] at w
  exact (show ∀ a : Bool, a.toNat+a.toNat+a.toNat ≠ 2 by decide) _ w

/-- A failure of transitivity with odd returns in every cylinder
forces a specific invariant branching pattern. -/
theorem dichotomy : Transitive ↔ OddReturn ∧ ¬ BranchLabel := by
  constructor
  · exact fun tr => ⟨odd_return tr,no_branch_label tr⟩
  · rintro ⟨h,q⟩
    exact Classical.byContradiction (fun v => q (branch_label h v))

end Rule30.Transit.Cuts
