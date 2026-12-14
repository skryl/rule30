import Rule30.TappedSelect

/-!
Every triple of tracks admits a raw selector. The two possible
destinations have the same meaning everywhere. The first tap A
selects B when true and D when false, with no phase correction.
-/
namespace Rule30.Ruler.Tapped.Tracks
variable (q : Tracks)

def Choose (s : Nat) (base : Bool) :=
  ∀ k, q.b k=base →
    q.b (k+s)=(q.b k ^^ q.a k) ∧ q.d (k+s)=(q.d k ^^ !q.a k)

private theorem cycle4 (s k : Nat) : q.splitAt s (k+4)=q.splitAt s k := by
  unfold splitAt delta
  rw [show k+4+s=k+s+4 by omega,q.b2.double k,q.b2.double (k+s),q.d4,q.d4]
  cases q.d k <;> cases q.d (k+s) <;> rfl

private theorem sign (s : Nat) (ok : s=1 ∨ s=3) :
    (q.splitAt s 0 ^^ q.splitAt s 1 ^^ q.splitAt s 2 ^^ q.splitAt s 3)=true := by
  have t : ∀ a b c d w x y z : Bool,
      (((a ^^ b) ^^ (w ^^ x)) ^^ ((b ^^ c) ^^ (x ^^ y)) ^^
       ((c ^^ d) ^^ (y ^^ z)) ^^ ((d ^^ a) ^^ (z ^^ !w)))=true
      ∧ (((a ^^ d) ^^ (w ^^ z)) ^^ ((b ^^ a) ^^ (x ^^ !w)) ^^
       ((c ^^ b) ^^ (y ^^ !x)) ^^ ((d ^^ c) ^^ (z ^^ !y)))=true := by decide +kernel
  have u := t (q.b 0) (q.b 1) (q.b 2) (q.b 3) (q.d 0) (q.d 1) (q.d 2) (q.d 3)
  unfold splitAt delta
  rcases ok with rfl|rfl
  · rw [q.b2.double 0,q.d4 0];exact u.1
  rw [q.b2.double 0,q.b2.double 1,q.b2.double 2,q.d4 0,q.d4 1,q.d4 2]
  exact u.2

private theorem majority (s : Nat) (ok : s=1 ∨ s=3) :
    ∃ b v, ∀ k, q.b k=b → q.splitAt s k=v := by
  have e : ∀ a b c d e f : Bool, (a ^^ b ^^ c ^^ d)=true →
      ∃ r v : Bool, (e=r → a=v) ∧ (f=r → b=v) ∧ ((!e)=r → c=v) ∧ ((!f)=r → d=v) := by
    decide +kernel
  obtain ⟨b,v,a0,a1,a2,a3⟩ :=
    e _ _ _ _ (q.b 0) (q.b 1) (q.sign s ok)
  refine ⟨b,v,?_⟩
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases lt : k<4
    · rcases (show k=0 ∨ k=1 ∨ k=2 ∨ k=3 by omega) with rfl|rfl|rfl|rfl
      · exact a0
      · exact a1
      · rw [q.b2 0];exact a2
      rw [q.b2 1];exact a3
    obtain ⟨j,rfl⟩ : ∃ j,k=j+4 := ⟨k-4,by omega⟩
    rw [q.b2.double j,q.cycle4];exact ih j (by omega)

private theorem one (k : Nat) :
    delta q.b 1 (k+1)= !delta q.b 1 k := by
  unfold delta
  rw [show k+1+1=k+2 by omega,q.b2]
  cases q.b k <;> cases q.b (k+1) <;> rfl

private theorem select : ∃ s, (s=1 ∨ s=3) ∧ ∀ k, delta q.b s k=q.a k := by
  by_cases eq : delta q.b 1 0=q.a 0
  · refine ⟨1,.inl rfl,?_⟩
    intro k
    induction k with
    | zero => exact eq
    | succ k ih => rw [q.one,q.a1,ih]
  refine ⟨3,.inr rfl,?_⟩
  intro k
  have h : delta q.b 1 k= !q.a k := by
    induction k with
    | zero => exact Bool.eq_not_of_ne eq
    | succ k ih => rw [q.one,q.a1,ih]
  unfold delta at h ⊢
  rw [show k+3=k+1+2 by omega,q.b2]
  exact (show ∀ a b c : Bool, (a ^^ b)= !c → (a ^^ !b)=c by decide) _ _ _ h

theorem direct :
    ∃ s, (s=1 ∨ s=3 ∨ s=5 ∨ s=7) ∧ ∃ b, q.Choose s b := by
  obtain ⟨s,ok,sel⟩ := q.select
  obtain ⟨b,v,agree⟩ := q.majority s ok
  cases v with
  | true =>
    refine ⟨s,by omega,b,?_⟩
    intro k hk
    exact (show ∀ a b c d u : Bool, (a ^^ b)=u →
      ((a ^^ b) ^^ (c ^^ d))=true → b=(a ^^ u) ∧ d=(c ^^ !u)
      by decide) _ _ _ _ _ (sel k) (agree k hk)
  | false =>
    refine ⟨s+4,by omega,b,?_⟩
    intro k hk
    rw [← Nat.add_assoc,q.b2.double,q.d4]
    exact (show ∀ a b c d u : Bool, (a ^^ b)=u →
      ((a ^^ b) ^^ (c ^^ d))=false → b=(a ^^ u) ∧ (!d)=(c ^^ !u)
      by decide) _ _ _ _ _ (sel k) (agree k hk)

end Rule30.Ruler.Tapped.Tracks
