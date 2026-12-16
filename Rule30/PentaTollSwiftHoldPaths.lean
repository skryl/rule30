import Rule30.PentaTollSwiftHoldLiteral

/-! Computable reachability on the residues of the western
program. A path of level n may use the residues 0 through n−1 as
intermediate vertices. The endpoints are unrestricted. -/
namespace Rule30.Penta.Toll.Swift.Hold.Paths
set_option Elab.async false
variable (edge : Nat → Nat → Bool)

def walk : Nat → Nat → Nat → Bool
  | 0,a,b => a==b || edge a b
  | n+1,a,b => walk n a b || (walk n a n && walk n n b)

theorem grow (n a b : Nat) (h : walk edge n a b=true) : walk edge (n+1) a b=true := by
  rw [walk,h,Bool.true_or]

theorem base (n a b : Nat) (h : a=b ∨ edge a b=true) : walk edge n a b=true := by
  induction n with
  | zero => rwa [walk,Bool.or_eq_true,beq_iff_eq]
  | succ n ih => exact grow _ _ _ _ ih

theorem join {n a b c : Nat} (l : b<n)
    (p : walk edge n a b=true) (q : walk edge n b c=true) : walk edge n a c=true := by
  induction n generalizing a c with
  | zero => omega
  | succ n ih =>
    simp only [walk,Bool.or_eq_true,Bool.and_eq_true] at p q ⊢
    by_cases h : b=n
    · subst b
      exact .inr ⟨p.elim id And.left,q.elim id And.right⟩
    have t : b<n := by omega
    obtain p|⟨s,p⟩ := p <;> obtain q|⟨q,u⟩ := q
    · exact .inl (ih t p q)
    · exact .inr ⟨ih t p q,u⟩
    · exact .inr ⟨s,ih t p q⟩
    exact .inr ⟨s,u⟩

theorem stable {S : Nat → Prop} (h : ∀a b,S a → edge a b=true → S b)
    {n a b : Nat} (s : S a) (p : walk edge n a b=true) : S b := by
  induction n generalizing a b with
  | zero =>
    rw [walk,Bool.or_eq_true,beq_iff_eq] at p
    exact p.elim (fun e => e ▸ s) (h a b s)
  | succ n ih =>
    rw [walk,Bool.or_eq_true,Bool.and_eq_true] at p
    exact p.elim (ih s) (fun r => ih (ih s r.1) r.2)

end Rule30.Penta.Toll.Swift.Hold.Paths
