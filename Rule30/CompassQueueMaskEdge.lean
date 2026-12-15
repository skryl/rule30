import Rule30.CompassQueueMaskLine

/-!
Every step smaller than the dyadic half-period reaches an odd
multiple of it. A monochromatic progression can therefore be
extended back to a predecessor of the opposite color.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Mask

theorem oddMultiple (k d : Nat) (a : 0<d) (h : d<2^k) :
    ∃ u z, u*d=2^k*z ∧ z%2=1 := by
  induction k generalizing d with
  | zero => rw [Nat.pow_zero] at h;omega
  | succ k ih =>
    by_cases b : d%2=1
    · exact ⟨2^(k+1),d,rfl,b⟩
    rw [Nat.pow_succ] at h
    obtain ⟨u,z,e,g⟩ := ih (d/2) (by omega) (by omega)
    refine ⟨u,z,?_,g⟩
    conv => lhs;rw [show d=d/2*2 by omega,←Nat.mul_assoc,e]
    rw [Nat.pow_succ,Nat.mul_right_comm]

theorem predecessor (f : Nat → Bool) (K u : Nat) (a : f 0=true)
    (b : ∀ i<K+1, f (u+i)=false) :
    ∃ j, f j=true ∧ ∀ i, 0<i → i≤K → f (j+i)=false := by
  induction u with
  | zero => exact False.elim (Bool.false_ne_true ((b 0 (by omega)).symm.trans a))
  | succ u ih =>
    cases e : f u with
    | true =>
      refine ⟨u,e,?_⟩
      intro i l h
      rw [show u+i=u+1+(i-1) by omega]
      exact b _ (by omega)
    | false =>
      apply ih
      intro i l
      cases i with
      | zero => exact e
      | succ i =>
        rw [show u+(i+1)=u+1+i by omega]
        exact b _ (by omega)

theorem change (q : Panel) (k t : Nat) {z : Nat} (b : z%2=1) :
    Degree.tap q k (t+2^k*z)=(!Degree.tap q k t) := by
  rw [Degree.tap,Degree.tap,q.stride,decide_eq_true b]
  cases q.stream t (q.tap k) <;> rfl

def isolated (q : Panel) (k K t d : Nat) :=
  Degree.tap q k t=true ∧ ∀ i, 0<i → i≤K → Degree.tap q k (t+i*d)=false

theorem isolate (Q K : Nat) (p : 2≤Q) :
    ∃ h, ∀ (q : Panel) (k t : Nat), Q^h≤2^k →
      ∃ a d, 0<d ∧ digits Q h d ∧ isolated q k K (t+a) d := by
  obtain ⟨h,_,g⟩ := line Q K p 2
  refine ⟨h,?_⟩
  intro q k t l
  let f : Paint := fun i => (Degree.tap q k (t+i)).toNat
  have c : colors 2 f := by
    intro i
    exact (show ∀ b : Bool, b.toNat<2 by decide) _
  obtain ⟨a,d,m,v,r⟩ := g f c
  have monochrome (j : Nat) (z : j<K+1) : Degree.tap q k (t+a+j*d)=Degree.tap q k (t+a) := by
    rw [Nat.add_assoc]
    exact (show ∀ b c : Bool, b.toNat=c.toNat → b=c by decide) _ _ (r _ z).2
  obtain ⟨s,b⟩ : ∃ s, ∀ j<K+1, Degree.tap q k (t+s+j*d)=true := by
    cases e : Degree.tap q k (t+a)
    · refine ⟨a+2^k,?_⟩
      intro j u
      rw [show t+(a+2^k)+j*d=t+a+j*d+2^k*1 by omega,change _ _ _ (by decide),monochrome j u,e]
      rfl
    exact ⟨a,fun j u => (monochrome j u).trans e⟩
  obtain ⟨u,z,e,a⟩ := oddMultiple k d m (Nat.lt_of_lt_of_le (v.less p) l)
  have start := b 0 (by omega)
  rw [Nat.zero_mul,Nat.add_zero] at start
  have endAt (i : Nat) (e' : i<K+1) : Degree.tap q k (t+s+(u+i)*d)=false := by
    rw [Nat.add_mul,e,Nat.add_comm (2^k*z),←Nat.add_assoc,change _ _ _ a,b _ e']
    rfl
  obtain ⟨j,x,y⟩ := predecessor (fun i => Degree.tap q k (t+s+i*d)) K u
    (by simpa using start) endAt
  refine ⟨s+j*d,d,m,v,?_,?_⟩
  · rw [←Nat.add_assoc];exact x
  intro i z a
  rw [←Nat.add_assoc, Nat.add_assoc (t+s), ←Nat.add_mul]
  exact y _ z a

end Rule30.Rotor.Front.Pair.Compass.Queue.Mask
