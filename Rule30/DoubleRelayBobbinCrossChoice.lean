import Rule30.DoubleRelayBobbinCrossControl

/-! Any sequence of two-bit controls of length k has a positive pair
of register contents bounded by 2^k each. The first control operates
on every A, the second on every B and all following X records. -/
namespace Rule30.DoubleRelay.Bobbin.Cross
set_option Elab.async false

def odd (n : Nat) : Bool := decide (n%2=1)
def translated (c : Choice) (u v : Bool) : Choice := (c.1 ^^ v,c.2 ^^ v ^^ u)
def dy (c d : Choice) := c.1 ^^ d.1
def dx (c d : Choice) := c.2 ^^ d.2 ^^ dy c d

private theorem parity (x y : Nat) : odd (x+y)=(odd x ^^ odd y) := by
  cases e : odd x <;> cases f : odd y <;>
    simp [odd] at * <;> omega

private theorem regroup (p x y u v : Bool) :
    (p ^^ (y ^^ v),p ^^ (y ^^ v) ^^ (x ^^ u))=
    translated (p ^^ y,p ^^ y ^^ x) u v := by decide +revert

theorem altered (s : State) (u v : Nat) :
    control (boost s 0 u v)=translated (control s) (odd u) (odd v) := by
  rw [choices,choices]
  simp only [boost,Nat.pow_zero,Nat.one_mul]
  change (s.p ^^ odd (s.y+v),s.p ^^ odd (s.y+v) ^^ odd (s.x+u))=_
  rw [parity,parity]
  exact regroup _ _ _ _ _

theorem independent (s : State) (k u v : Nat) :
    (∀j<k,trace (boost s k u v) j=trace s j) ∧
    trace (boost s k u v) k=translated (trace s k) (odd u) (odd v) := by
  obtain ⟨a,q,r,e,f,g⟩ := lift s k u v
  exact ⟨a,by rw [trace,g,altered,trace,odd,odd,odd,odd,e,f]⟩

private theorem inverse (c d : Choice) :
    translated c (odd (dx c d).toNat) (odd (dy c d).toNat)=d := by
  rcases c with ⟨a,b⟩
  rcases d with ⟨r,s⟩
  decide +revert

def prescribe (f : Nat → Choice) : Nat → State
  | 0 => ⟨false,1,1⟩
  | k+1 =>
    let s := prescribe f k
    boost s k (dx (trace s k) (f k)).toNat (dy (trace s k) (f k)).toNat

theorem choose (f : Nat → Choice) (k : Nat) :
    let s := prescribe f k
    s.p=false ∧ 0<s.x ∧ s.x≤2^k ∧ 0<s.y ∧ s.y≤2^k ∧ ∀j<k,trace s j=f j := by
  induction k with
  | zero => simp [prescribe]
  | succ k ih =>
    let s := prescribe f k
    have u := independent s k (dx (trace s k) (f k)).toNat (dy (trace s k) (f k)).toNat
    have a : s.p=false := ih.1
    have b : 0<s.x ∧ s.x≤2^k := ⟨ih.2.1,ih.2.2.1⟩
    have c : 0<s.y ∧ s.y≤2^k := ⟨ih.2.2.2.1,ih.2.2.2.2.1⟩
    have z (r : Bool) : 2^k*r.toNat≤2^k := by cases r <;> simp
    have d := z (dx (trace s k) (f k))
    have e := z (dy (trace s k) (f k))
    let t := boost s k (dx (trace s k) (f k)).toNat (dy (trace s k) (f k)).toNat
    change t.p=false ∧ 0<t.x ∧ t.x≤2^(k+1) ∧ 0<t.y ∧ t.y≤2^(k+1) ∧ ∀j<k+1,trace t j=f j
    rw [Nat.pow_succ]
    refine ⟨a,by dsimp only [t,boost];omega,by dsimp only [t,boost];omega,
      by dsimp only [t,boost];omega,by dsimp only [t,boost];omega,?_⟩
    intro j l
    by_cases q : j=k
    · subst j
      exact u.2.trans (inverse _ _)
    exact (u.1 j (by omega)).trans (ih.2.2.2.2.2 j (by omega))

end Rule30.DoubleRelay.Bobbin.Cross
