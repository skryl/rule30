import Rule30.TransitThirdBit
import Rule30.TransitPhysical

/-!
Odd-time returns alone are equivalent to transitivity. The potential
branch-label obstruction from TransitDichotomy would force a locally
readable bit alternating on every tick.
-/
namespace Rule30.Transit.Cuts

def high (z : X) := tail (tail (tail z))

def zone (D : Domain) (e : X → Bool) : Domain :=
  fun z => Deep D (high z) ∧ e (high z) = true ∧ e (tail z) = false

def clock (e : X → Bool) (z : X) := z.val 0 ^^ rank e (high z)

variable {D : Domain} {e : X → Bool}

private theorem both_open {E : Domain} (d : IsOpen D) (a : IsOpen E) :
    IsOpen (fun x => D x ∧ E x) := by
  rintro x ⟨dx,ex⟩
  obtain ⟨n,h⟩ := d x dx
  obtain ⟨m,v⟩ := a x ex
  exact ⟨n+m,fun y q => ⟨h _ (Near.mono q (by omega)),v _ (Near.mono q (by omega))⟩⟩

theorem deep_open (o : IsOpen D) : IsOpen (Deep D) :=
  both_open o (both_open (pair_open o) (both_open (pair_open (pair_open o))
    (pair_open (pair_open (pair_open o)))))

theorem deep_dense (d : Dense D) (o : IsOpen D) : Dense (Deep D) := by
  have p := pair_dense d o
  have q := pair_dense p (pair_open o)
  exact d.inter o (p.inter (pair_open o)
    (q.inter (pair_open (pair_open o)) (pair_dense q (pair_open (pair_open o)))))

theorem deep_stable (s : Invariant D) : Invariant (Deep D) :=
  fun _ d => ⟨s _ d.1,pair_invariant s _ d.2.1,
    pair_invariant (pair_invariant s) _ d.2.2.1,
    pair_invariant (pair_invariant (pair_invariant s)) _ d.2.2.2⟩

theorem zone_exists (d : Dense D) (l : Local D e) (r : Rule D e) :
    ∃ z, zone D e z := by
  obtain ⟨y,_,p⟩ := deep_dense d l.isOpen 0 zero
  have first : ∃ x, D x ∧ e x = true := by
    have sum := r _ p.1 p.2.1
    by_cases b : e y = true
    · exact ⟨y,p.1,b⟩
    exact ⟨cons false y,p.2.1.1,(show ∀ a b c : Bool,
      a.toNat+b.toNat+c.toNat = 2 → a ≠ true → b = true by decide) _ _ _ sum b⟩
  obtain ⟨x,dx,w⟩ := first
  obtain ⟨n,a⟩ := l _ dx
  obtain ⟨u,q,f⟩ := deep_dense d l.isOpen n x
  have val := (a _ q).2.trans w
  obtain ⟨b,c,k⟩ := fourth r f val
  exact ⟨cons false (cons b (cons c u)),f,val,k⟩

theorem tail_mem (z : X) (d : Deep D (high z)) : D (tail z) := by
  have q (a b : Bool) : D (cons a (cons b (high z))) := by
    cases b <;> cases a
    · exact d.2.2.1.1.1
    · exact d.2.2.1.1.2
    · exact d.2.2.1.2.1
    · exact d.2.2.1.2.2
  simpa only [high,cons_tail] using q ((tail z).val 0) ((tail (tail z)).val 0)

theorem zone_stable (s : Invariant D) (u : ∀ x, D x → e (next x) = e x) :
    Invariant (zone D e) := by
  rintro z ⟨d,b,c⟩
  exact ⟨deep_stable s _ d,(u _ d.1).trans b,(u _ (tail_mem z d)).trans c⟩

theorem clock_local (l : Local D e) : Local (zone D e) (clock e) := by
  rintro z ⟨d,b,c⟩
  obtain ⟨n,a⟩ := deep_open l.isOpen _ d
  obtain ⟨m,f⟩ := l _ d.1
  obtain ⟨k,g⟩ := l _ (tail_mem z d)
  obtain ⟨p,h⟩ := rank_local l _ d.2.2.2
  refine ⟨n+m+k+p+3,fun y q => ?_⟩
  have highEq : Near (n+m+k+p) (high z) (high y) :=
    Near.tail (Near.tail (Near.tail q))
  have short : Near k (tail z) (tail y) := Near.tail (Near.mono q (by omega))
  have val := (h _ (Near.mono highEq (by omega))).2
  exact ⟨⟨a _ (Near.mono highEq (by omega)),(f _ (Near.mono highEq (by omega))).2.trans b,
    (g (tail y) short).2.trans c⟩,by unfold clock;rw [val,q 0 (by omega)]⟩

theorem clock_alternates (u : ∀ x, D x → e (next x) = e x) (r : Rule D e)
    (z : X) (p : zone D e z) : (clock e (next z) ^^ clock e z) = true := by
  let a := (tail z).val 0
  let b := (tail (tail z)).val 0
  have eq : cons a (cons b (high z)) = tail z := by simp only [a,b,high,cons_tail]
  have law := rank_change u r p.1 p.2.1 a b (by rw [eq]; exact p.2.2)
  rw [eq] at law
  change (((z.val 0 ^^ drive (tail z)) ^^ rank e (next (high z))) ^^
    (z.val 0 ^^ rank e (high z))) = true
  exact (show ∀ a b c d : Bool, ((c ^^ d) ^^ b) = true →
    (((a ^^ b) ^^ c) ^^ (a ^^ d)) = true by decide) _ _ _ _ law

theorem OddReturn.no_branch (h : OddReturn) : ¬ BranchLabel := by
  rintro ⟨D,e,d,s,l,u,p⟩
  have r : Rule D e := p
  obtain ⟨z,f⟩ := zone_exists d l r
  have law : Law (zone D e) (fun _ => true) :=
    ⟨clock e,zone_stable s u,clock_local l,clock_alternates u r⟩
  exact h.excludes law _ f

/-- No prescribed data change is needed. Odd return times alone
suffice for all prefix transitions. -/
theorem odd_iff : OddReturn ↔ Transitive :=
  ⟨fun h => dichotomy.mpr ⟨h,h.no_branch⟩,odd_return⟩

theorem odd_physical : OddReturn ↔ Physical := odd_iff.trans physical_iff.symm

end Rule30.Transit.Cuts
