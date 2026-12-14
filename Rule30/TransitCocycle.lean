import Rule30.TransitSpace

/-!
If the exterior map is transitive, no locally visible binary label on a
dense invariant open set can have a nonzero increment depending only on
which of the three strip actions is applied. Taking the difference
between the two possible leading bits reduces the question to a label
which alternates on every tick.
-/
namespace Rule30.Transit
open Arithmetic

def Color (g : Signal → Bool) : Prop :=
  ∃ (D : Domain) (h : X → Bool), Dense D ∧ Invariant D ∧ Local D h ∧
    ∀ x, D x → (h (next x) ^^ h x) = g (key x)

def derivative (g : Signal → Bool) : Signal → Bool :=
  fun s => g (false,s.1) ^^ g (true,s.1)

theorem Color.diff {g : Signal → Bool} (c : Color g) : Color (derivative g) := by
  obtain ⟨D,h,d,s,l,e⟩ := c
  let E : Domain := fun x => D (cons false x) ∧ D (cons true x)
  let k := fun x => h (cons false x) ^^ h (cons true x)
  refine ⟨E,k,(d.prepend false).inter (l.isOpen.prepend false) (d.prepend true), ?_, ?_, ?_⟩
  · intro x dx
    have a := s _ dx.1
    have b := s _ dx.2
    rw [next_cons] at a b
    unfold E
    cases u : x.val 0 || x.val 1 <;> rw [u] at a b
    · exact ⟨a,b⟩
    · exact ⟨b,a⟩
  · intro x dx
    obtain ⟨n,a⟩ := l _ dx.1
    obtain ⟨m,b⟩ := l _ dx.2
    refine ⟨n+m,fun y v => ?_⟩
    have p := a _ (Near.mono (Near.cons false v) (by omega))
    have q := b _ (Near.mono (Near.cons true v) (by omega))
    exact ⟨⟨p.1,q.1⟩,by unfold k; rw [p.2,q.2]⟩
  · intro x dx
    have a := e _ dx.1
    have b := e _ dx.2
    rw [next_cons] at a b
    change (k (next x) ^^ k x) = (g (key (cons false x)) ^^ g (key (cons true x)))
    rw [← a,← b]
    unfold k
    generalize (x.val 0 || x.val 1) = j
    have perm (j a b c d : Bool) :
        ((a ^^ b) ^^ (c ^^ d)) =
        (((if j then b else a) ^^ c) ^^ ((if j then a else b) ^^ d)) := by decide +revert
    cases j
    · exact perm false _ _ _ _
    · exact perm true _ _ _ _

private theorem shiftTwo {D : Domain} {h : X → Bool} (tr : Transitive)
    (s : Invariant D) (l : Local D h) (e : ∀ x, D x → (h (next x) ^^ h x) = true)
    {x : X} (a : D x) (b : D (tail x)) (c : D (tail (tail x))) :
    h x = h (tail (tail x)) := by
  let E := fun x => D x ∧ D (tail x)
  let q := fun x => h x ^^ h (tail x)
  have le : Local E q := by
    intro y dy
    obtain ⟨n,u⟩ := l _ dy.1
    obtain ⟨m,v⟩ := l _ dy.2
    refine ⟨n+m+1,fun z f => ?_⟩
    have p := u _ (Near.mono f (by omega))
    have r := v _ (Near.mono (Near.tail f) (by omega))
    exact ⟨⟨p.1,r.1⟩, by unfold q; rw [p.2,r.2]⟩
  have se : Invariant E := fun _ d => ⟨s _ d.1,s _ d.2⟩
  have ie : ∀ y, E y → q (next y) = q y := by
    intro y d
    unfold q
    rw [next_tail]
    exact (show ∀ a b c d : Bool, (a ^^ b) = true → (c ^^ d) = true →
      (a ^^ c) = (b ^^ d) by decide) _ _ _ _ (e _ d.1) (e _ d.2)
  exact (show ∀ a b c : Bool, (a ^^ b) = (b ^^ c) → a = c by decide)
    _ _ _ (le.constant tr se ie (x:=x) (y:=tail x) ⟨a,b⟩ ⟨b,c⟩)

private theorem propagate {D : Domain} {h : X → Bool} (tr : Transitive)
    (d : Dense D) (s : Invariant D) (l : Local D h)
    (e : ∀ x, D x → (h (next x) ^^ h x) = true) {x : X} (a : D x) (n : Nat) (y : X) :
    ∃ z, Near n y z ∧ D z ∧ h z = h x := by
  induction n using Nat.strongRecOn generalizing y with
  | ind n ih =>
    by_cases hn : n = 0
    · exact ⟨x,fun _ hi => by omega,a,rfl⟩
    let p := y.val 0
    let r := y.val 1
    obtain ⟨z,q,dz,hz⟩ := ih (n-2) (by omega) (tail (tail y))
    obtain ⟨m,v⟩ := l _ dz
    have both := (d.prepend r).inter (l.isOpen.prepend r) ((d.prepend p).prepend r)
    obtain ⟨w,u,dw,dw'⟩ := both (n-2+m) z
    have c := v w (Near.mono u (by omega))
    refine ⟨cons p (cons r w),?_, dw', (shiftTwo tr s l e dw' dw c.1).trans (c.2.trans hz)⟩
    have t := Near.cons p (Near.cons r (Near.trans q (Near.mono u (by omega))))
    have v' : cons p (cons r (tail (tail y))) = y := by
      change cons (y.val 0) (cons ((tail y).val 0) (tail (tail y))) = y
      rw [cons_tail,cons_tail]
    rw [v'] at t
    exact Near.mono t (by omega)

/-- An alternating local label is incompatible with transitivity. -/
theorem noAlternation (tr : Transitive) : ¬ Color (fun _ => true) := by
  rintro ⟨D,h,d,s,l,e⟩
  obtain ⟨x,_,a⟩ := d 0 zero
  obtain ⟨n,q⟩ := l _ (s _ a)
  obtain ⟨y,w,_,u⟩ := propagate tr d s l e a n (next x)
  have eq := ((q y w).2).symm.trans u
  have k := e _ a
  rw [eq,Bool.xor_self] at k
  contradiction

/-- The only increment depending on the physical single-tick action is
zero. The two signals beginning with true give the same action. -/
theorem Color.trivial {g : Signal → Bool} (c : Color g) (tr : Transitive)
    (same : g (true,false) = g (true,true)) (u : Signal) : g u = false := by
  have h : g (false,false) = g (false,true) := by
    apply Classical.byContradiction; intro ne
    have e : derivative (derivative g) = fun _ => true := by
      funext v
      unfold derivative
      dsimp only
      rw [same]
      exact (show ∀ a b c : Bool, a ≠ b → ((a ^^ c) ^^ (b ^^ c)) = true by decide)
        _ _ _ ne
    exact noAlternation tr (e ▸ c.diff.diff)
  have k : g (false,true) = g (true,true) := by
    apply Classical.byContradiction; intro ne
    have e : derivative g = fun _ => true := by
      funext v
      unfold derivative
      cases v.1 <;> (try simp only [h,same]) <;>
        exact (show ∀ a b : Bool, a ≠ b → (a ^^ b) = true by decide) _ _ ne
    exact noAlternation tr (e ▸ c.diff)
  have all (v : Signal) : g v = g (true,true) := by
    rcases v with ⟨a,b⟩
    cases a <;> cases b <;> simp [h,k,same]
  rw [all]
  cases e : g (true,true) with
  | false => rfl
  | true =>
    have eq : g = fun _ => true := funext fun v => (all v).trans e
    exact False.elim (noAlternation tr (eq ▸ c))

end Rule30.Transit
