import Rule30.BobbinLogicTailPrimeEpochSwitchScanHorizon

/-! Joint observation of the two outward light fronts on arbitrary
periodic exteriors. The common clock can share the dyadic factor. -/

namespace Rule30.WriteChain.Scan.West

open Clock (Returns)

set_option maxHeartbeats 5000000

variable {x : Row} {a b : Int} {q r : Nat}

def East (x : Row) (b : Int) (r : Nat) := ∀j, b<j → x (j+↑r)=x j

def opposite (x : Row) (b : Int) (d t : Nat) : Nat → Bool :=
  fun j => Cascade.frame x b t (↑d-1-↑j)

abbrev Picture := (Nat → Bool) × (Nat → Bool)

/-- At time t, read every site at or west of a+5*k-t and every
site at or east of b-d+1+t. -/
def fronts (x : Row) (a b : Int) (k d t : Nat) : Picture :=
  (view x (a+↑(5*k:Nat)) t,opposite x b d t)

def commonBound (q r k d : Nat) := 8*2^(q+r+max k d)+2*k

theorem multiples {α : Type} {f : Nat → α} {s p : Nat}
    (h : ∀t, s≤t → f (t+p)=f t) (m t : Nat) (l : s≤t) :
    f (t+p*m)=f t := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.mul_succ,←Nat.add_assoc,h _ (by omega),ih]

private theorem divides (p u : Nat) {k m : Nat} (h : k≤m) :
    p*2^k ∣ p*u*2^m := by
  refine ⟨2^(m-k)*u,?_⟩
  rw [←Nat.mul_assoc, Nat.mul_assoc p (2^k),←Nat.pow_add,Nat.add_sub_of_le h,
    Nat.mul_right_comm p u]

/-- The temporal period of the joint observation divides a common
multiple of the exterior periods and a single power of two. -/
theorem together (w : Exterior x a q) (e : East x b r) (hq : 0<q) (hr : 0<r)
    (k d : Nat) :
    ∃s p, 0<p ∧ s+p≤commonBound q r k d ∧
      ∀t, s≤t → fronts x a b k d (t+p)=fronts x a b k d t := by
  obtain ⟨s,p,hp,lp,v⟩ := w.start hq
  obtain ⟨u,f,hf,lf,y⟩ := Cascade.periodic_tail_repeat x b r hr e
  let m := max k d
  let t₀ := s+5*(p*2^k-p)+2*k
  let T := p*f*2^m
  have west := blocks v hp k
  have east (t : Nat) (l : u≤t) : opposite x b d (t+f*2^d)=opposite x b d t := by
    funext j
    have z := Cascade.repeat_from_tail x b u f y d (t-u) (↑d-1-↑j) (by omega)
    rw [Nat.add_sub_of_le l] at z
    exact z
  have l : k≤m := Nat.le_max_left _ _
  have h : d≤m := Nat.le_max_right _ _
  refine ⟨t₀+u,T,Nat.mul_pos (Nat.mul_pos hp hf) (Nat.two_pow_pos _),?_,?_⟩
  · have l₁ : s≤2^(q+r+m) := Nat.le_trans (show s≤2^q by omega)
      (Nat.pow_le_pow_right (by decide) (by omega))
    have l₂ : u≤2^(q+r+m) := Nat.le_trans (show u≤2^r by omega)
      (Nat.pow_le_pow_right (by decide) (by omega))
    have l₃ : p*2^k≤2^(q+r+m) := by
      have g := Nat.mul_le_mul_right (2^k) (show p≤2^q by omega)
      rw [←Nat.pow_add] at g
      exact Nat.le_trans g (Nat.pow_le_pow_right (by decide) (by omega))
    have l₄ : T≤2^(q+r+m) := by
      rw [Nat.pow_add,Nat.pow_add]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) (by omega))
    change t₀+u+T≤8*2^(q+r+m)+2*k
    unfold t₀
    omega
  intro t ht
  apply Prod.ext
  · have g : p*2^k ∣ T := divides p f l
    obtain ⟨n,z⟩ := g
    have a₀ := (west.later (show s+5*(p*2^k-p)+2*k≤t by unfold t₀ at *;omega)).times n
    rw [←z] at a₀
    funext j
    exact a₀ _ (by omega)
  have g : f*2^d ∣ T := by rw [show T=f*p*2^m by unfold T;rw [Nat.mul_comm p f]];exact divides f p h
  obtain ⟨n,z⟩ := g
  rw [z]
  exact multiples east n t (by omega)

end Rule30.WriteChain.Scan.West
