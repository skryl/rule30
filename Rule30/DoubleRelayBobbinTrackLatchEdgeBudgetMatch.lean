import Rule30.DoubleRelayBobbinTrackLatchEdgeBudgetCost

/-! A finite-period-free bound. The first 2k+1 disjoint genuine
matches after the start force an alarm despite any k lost pulses. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Latch.Edge.Budget
set_option Elab.async false

variable {f : Nat → Prop} {lit : Bool} {g : Nat → Bool} {xs : List Nat}
    {a b start n k : Nat}

inductive Series (lit : Bool) (f : Nat → Prop) (start : Nat) : Nat → Nat → Prop where
  | empty : Series lit f start 0 start
  | add {i t a b : Nat} : Series lit f start i t → t≤a → Match lit f a b →
      Series lit f start (i+1) (b+1)

theorem Series.later (s : Series lit f start n b) : start≤b := by
  induction s with
  | empty => exact Nat.le_refl _
  | add _ l p ih => have := p.1.2.1;omega

theorem Feed.balance (p : Feed f g start xs) (s : Series lit f start n b) (k : Nat) :
    score lit k g b=k+1 ∨ n≤score lit k g b+spent xs b := by
  induction s with
  | empty => exact .inr (Nat.zero_le _)
  | @add m t a b h l u ih =>
    have i := u.1.2.1
    have y := mono lit k g l
    have z := spent_mono xs l
    have w := p.charge (Nat.le_trans h.later l) u k
    have := mono lit k g (show t≤b+1 by omega)
    have := limit lit k g (b+1)
    omega

theorem Feed.complete (p : Feed f g start xs) (budget : xs.length≤k)
    (s : Series lit f start n b) (enough : 2*k<n) : alarm lit k g b=true := by
  have := p.balance s k
  have := spent_le xs b
  have := limit lit k g b
  rw [alarm,decide_eq_true_eq]
  omega

def Often (lit : Bool) (f : Nat → Prop) :=
  ∀z,∃a b,z≤a ∧ Match lit f a b

theorem Often.many (h : Often lit f) (start n : Nat) :
    ∃b,Series lit f start n b := by
  induction n with
  | zero => exact ⟨_,.empty⟩
  | succ n ih =>
    obtain ⟨t,s⟩ := ih
    obtain ⟨a,b,l,r⟩ := h t
    exact ⟨_,s.add l r⟩

theorem Feed.equivalent (p : Feed f g start xs) (budget : xs.length≤k)
    {H : Prop} (yes : H → Often lit f) (safe : Duo.pair lit f → H) (bound : Nat) :
    (∃n,bound≤n ∧ ∀m,n≤m → alarm lit k g m=true) ↔ H := by
  constructor
  · rintro ⟨n,_,v⟩
    exact safe (p.sound budget (v n (Nat.le_refl _)))
  intro u
  obtain ⟨b,s⟩ := (yes u).many start (2*k+1)
  have z := p.complete budget s (by omega)
  exact ⟨b+bound,by omega,fun _ h => stable z (by omega)⟩

end Rule30.DoubleRelay.Bobbin.Track.Latch.Edge.Budget
