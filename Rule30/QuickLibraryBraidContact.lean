import Rule30.QuickLibraryBraidPulse

/-!
A branch that can pass a target must make contact with that target
or the site immediately before it. The first contact depends only on
the rays strictly above the target. The target and all lower data can
vary freely. Two possible local operations result.
-/
namespace Rule30.Quick.Seven.Library.Braid

structure Drive where
  near : Bool → Bool
  far : Bool → Bool

def Drive.mask (d : Drive) (q : Bool) := d.near q || d.far q

def Drive.active (d : Drive) :=
  d.near false≠d.near true ∨
    (d.near false=false ∧ d.near true=false ∧ d.far false≠d.far true)

def drive (x : Row) (j r : Int) (t : Nat) : Drive where
  near q := moving (set x j q) t (r+1)
  far q := moving (set x j q) t (r+2)

structure Contact (x : Row) (j r : Int) (t : Nat) (d : Drive) : Prop where
  lower : r<j
  reached : d.active
  exact : drive x j r t=d
  early : ∀ u<t, ¬(drive x j r u).active

variable {x y : Row} {j r : Int} {n t : Nat} {d : Drive}

private theorem quiet (h : ¬d.active) :
    d.near false=d.near true ∧ d.mask false=d.mask true := by
  have a : d.near false=d.near true := Decidable.byContradiction (fun k => h (.inl k))
  refine ⟨a,?_⟩
  by_cases b : d.near false=false
  · have e : d.far false=d.far true := Decidable.byContradiction (fun k => h (.inr ⟨b,a.symm.trans b,k⟩))
    rw [Drive.mask,Drive.mask,e,a]
  have v : d.near false=true := by cases e : d.near false <;> simp [e] at b ⊢
  rw [Drive.mask,Drive.mask,←a,v]
  rfl

private theorem pass (low : r<j) (h : ∀ u<t, ¬(drive x j r u).active) :
    ∀ i≤r, moving (set x j false) t i=moving (set x j true) t i := by
  induction t with
  | zero =>
    intro i hi
    rw [moving_zero,moving_zero,set,set,if_neg (by omega),if_neg (by omega)]
  | succ t ih =>
    have a := ih (fun u hu => h u (by omega))
    have b := quiet (h t (by omega))
    intro i hi
    rw [moving_step,moving_step,a i hi]
    by_cases c : i=r
    · subst i
      exact congrArg (Bool.xor _) b.2
    by_cases e : i=r-1
    · rw [a (i+1) (by omega),show i+2=r+1 by omega]
      exact congrArg (fun z => Bool.xor _ (_ || z)) b.1
    rw [a _ (by omega),a _ (by omega)]

private theorem earliest (x : Row) (j r : Int) (n : Nat) :
    (∃ t<n, (drive x j r t).active ∧ ∀ u<t, ¬(drive x j r u).active) ∨
      ∀ t<n, ¬(drive x j r t).active := by
  induction n with
  | zero => exact .inr (fun _ h => by omega)
  | succ n ih =>
    rcases ih with ⟨t,lt,h,g⟩|b
    · exact .inl ⟨t,by omega,h,g⟩
    by_cases c : (drive x j r n).active
    · exact .inl ⟨n,by omega,c,b⟩
    right
    intro t lt
    rcases Nat.eq_or_lt_of_le (show t≤n by omega) with e|l
    · exact e.symm ▸ c
    exact b t l

theorem contact (low : r<j) (i : Int) (le : i≤r)
    (diff : moving (set x j false) n i≠moving (set x j true) n i) :
    ∃ t<n, ∃ d, Contact x j r t d := by
  rcases earliest x j r n with ⟨t,lt,h,g⟩|b
  · exact ⟨t,lt,_,low,h,rfl,g⟩
  exact False.elim (diff (pass low b i le))

theorem set_same (x : Row) (j : Int) : set x j (!x (j+7))=x := by
  funext i
  rw [set]
  split
  next e => rw [e,Bool.not_not]
  rfl

theorem Contact.unchanged (h : Contact x j r t d) (q : Bool)
    (u : Nat) (le : u≤t) (i : Int) (lo : i≤r) :
    moving (set x j q) u i=moving x u i := by
  have a := pass h.lower (t:=u) (fun v hv => h.early v (by omega)) i lo
  have b := congrArg (fun z => moving z u i) (set_same x j)
  change moving (set x j (!x (j+7))) u i=moving x u i at b
  cases q <;> cases e : (!x (j+7)) <;> rw [e] at b <;>
    first | exact b | exact a.trans b | exact a.symm.trans b

private theorem same (eq : ∀ i>r, y i=x i) (u : Nat) (i : Int) (hi : r<i) :
    moving y u i=moving x u i := by
  apply light_cone
  intro z lo _
  exact eq _ (by omega)

theorem Contact.copy (h : Contact x j r t d) (eq : ∀ i>r, y i=x i) :
    Contact y j r t d := by
  have e (q : Bool) : ∀ i>r, set y j q i=set x j q i := by
    intro i hi
    rw [set,set,eq i hi]
  have u (v : Nat) : drive y j r v=drive x j r v := by
    unfold drive
    congr 1 <;> funext q <;> exact same (e q) v _ (by omega)
  exact ⟨h.lower,h.reached,(u _).trans h.exact,fun v hv => by rw [u];exact h.early v hv⟩

def pair (x : Row) (r : Int) : Record := (x r,x (r-1))

def Drive.write (d : Drive) (q : Bool) (w : Record) : Record :=
  (w.1 ^^ d.mask q,w.2 ^^ (w.1 || d.near q))

private theorem either (f : Bool → Bool) (h : f false≠f true) (q : Bool) :
    f q=(q ^^ f false) := by
  cases q
  · simp
  cases e : f false <;> cases u : f true <;> simp [e,u] at h ⊢

/-- Either one address masks the generated bit, or the command
writes that bit as its old value XOR an address-dependent mask. -/
theorem Drive.forms (h : d.active) :
    (∃ b, ∀ q w, (d.write q w).2=(w.2 ^^ (w.1 || (q ^^ b)))) ∨
    (∃ b, ∀ q w, d.write q w=(w.1 ^^ (q ^^ b),w.2 ^^ w.1)) := by
  rcases h with e|⟨a,b,e⟩
  · exact .inl ⟨d.near false,fun q w => by rw [Drive.write,either d.near e]⟩
  right
  refine ⟨d.far false,?_⟩
  intro q w
  have u : d.near q=false := by cases q <;> assumption
  rw [Drive.write,Drive.mask,u,Bool.false_or,Bool.or_false,either d.far e]

theorem Contact.write (h : Contact x j r t d) (q : Bool) :
    pair (moving (set x j q) (t+1)) r = d.write q (pair (moving x t) r) := by
  rw [←h.exact,Drive.write,pair,pair,moving_step,moving_step,
    show r-1+1=r by omega,show r-1+2=r+1 by omega,
    h.unchanged q t (by omega) r (by omega),h.unchanged q t (by omega) (r-1) (by omega)]
  rfl

theorem Contact.actual (h : Contact x j r t d) :
    pair (moving x (t+1)) r = d.write (!x (j+7)) (pair (moving x t) r) := by
  have u := h.write (!x (j+7))
  rwa [set_same] at u

end Rule30.Quick.Seven.Library.Braid
