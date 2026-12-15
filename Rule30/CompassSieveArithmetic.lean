import Rule30.CompassAbacusOrbit

/-!
Remove simultaneous factors of two and three from a positive
integer. The branch for extra unary tokens depends on the mask
alone. Neither operand enters that choice.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Sieve

def strip (d : Nat) : Nat → Nat → Nat
  | 0,x => x
  | h+1,x => if x%d=0 then strip d h (x/d) else x

theorem splitPower (d h x : Nat) (p : 1<d) (q : 0<x) (u : x≤h) :
    ∃ m, m<h ∧ x=d^m*strip d h x ∧ strip d h x%d≠0 := by
  induction h generalizing x with
  | zero => omega
  | succ h ih =>
    rw [strip]
    split
    · next e =>
      have v : d*(x/d)=x := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero e)
      have l := Nat.div_lt_self q p
      have a : 0<x/d := by
        by_cases z : x/d=0
        · rw [z,Nat.mul_zero] at v;omega
        exact Nat.pos_of_ne_zero z
      obtain ⟨m,b,c,f⟩ := ih _ a (by omega)
      exact ⟨m+1,by omega,by rw [Nat.pow_succ',Nat.mul_assoc,←c,v],f⟩
    next e => exact ⟨0,by omega,by simp,e⟩

def height (n h : Nat) := h+(n+1)+(n+1)
def target (n h : Nat) := 6^height n h
def capacity (n : Nat) := 3^(n+1)*(n+1)

def scale (n c : Nat) :=
  if strip 6 c c%2=1 then 3^(n+1) else 2^(n+1)

def fill (n c a : Nat) := scale n c*a

theorem small (n : Nat) : n≤6^n :=
  Nat.le_trans (Nat.le_of_lt Nat.lt_two_pow_self) (Nat.pow_le_pow_left (by decide) _)

theorem space (n : Nat) : 0<capacity n :=
  Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.succ_pos _)

theorem fits (n c a : Nat) (l : a≤n) : fill n c a≤capacity n := by
  apply Nat.mul_le_mul _ (by omega)
  unfold scale
  split
  · exact Nat.le_refl _
  exact Nat.pow_le_pow_left (by decide) _

theorem room (n h c : Nat) (u : c≤h) : c*capacity n≤target n h := by
  rw [target,height,Nat.pow_add,Nat.pow_add,Nat.mul_assoc]
  exact Nat.mul_le_mul (Nat.le_trans u (small _))
    (Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) _) (small _))

theorem grow (n c a b : Nat) (e : a<b) : fill n c a<fill n c b := by
  have p : 0<scale n c := by unfold scale;split <;> exact Nat.pow_pos (by decide)
  exact Nat.mul_lt_mul_of_pos_left e p

def skew (z : Nat) :=
  (z%2=1 ∧ z%3=0) ∨ (z%2=0 ∧ z%3≠0)

theorem lift (m b h k x y u v : Nat) (l : b≤h) (p : m+b<k)
    (e : x*y=6) :
    6^k+(6^m*u)*((y^h)*(x^b*v))=
      6^(m+b)*(6^(k-(m+b))+u*y^(h-b)*v) := by
  have f : y^h*x^b=6^b*y^(h-b) := by
    rw [←e,Nat.mul_pow,Nat.mul_assoc,←Nat.pow_add,Nat.add_sub_of_le l,Nat.mul_comm]
  rw [Nat.mul_add,←Nat.pow_add,Nat.add_sub_of_le (Nat.le_of_lt p),Nat.pow_add 6 m b,
    ←Nat.mul_assoc (y^h),f]
  ac_rfl

theorem multiple (i j : Nat) (l : i<j) : 6^(j-i)%6=0 := by
  rw [show j-i=(j-i-1)+1 by omega,Nat.pow_succ,Nat.mul_mod_left]

theorem splitExcess (n h c d : Nat) (a : 0<c) (u : c≤h) (b : 0<d) (v : d≤n) :
    ∃ k r, target n h+c*fill n c d=6^k*r ∧ skew r := by
  obtain ⟨m,f,g,p⟩ := splitPower 6 c c (by decide) a (Nat.le_refl _)
  let w := strip 6 c c
  rw [target,fill,scale]
  split
  · next e =>
    obtain ⟨l,q,y,z⟩ := splitPower 2 n d (by decide) b v
    have t : m+l<height n h := by unfold height;omega
    have s := lift m l (n+1) (height n h) 2 3 w (strip 2 n d) (by omega) t (by decide)
    rw [←g,←y] at s
    refine ⟨m+l,_,s,.inl ⟨?_,?_⟩⟩
    · have o := multiple _ _ t
      rw [Nat.add_mod,Nat.mul_mod,Nat.mul_mod w,Abacus.odds]
      unfold w
      rw [e,show strip 2 n d%2=1 by omega];omega
    · rw [show n+1-l=n-l+1 by omega,Nat.pow_succ,←Nat.mul_assoc w,
        Nat.mul_right_comm _ 3]
      have := multiple _ _ t
      omega
  next e =>
    obtain ⟨l,q,y,z⟩ := splitPower 3 n d (by decide) b v
    have t : m+l<height n h := by unfold height;omega
    have s := lift m l (n+1) (height n h) 3 2 w (strip 3 n d) (by omega) t (by decide)
    rw [←g,←y] at s
    refine ⟨m+l,_,s,.inr ⟨?_,?_⟩⟩
    · rw [show n+1-l=n-l+1 by omega,Nat.pow_succ,←Nat.mul_assoc w,
        Nat.mul_right_comm _ 2]
      have := multiple _ _ t
      omega
    · have o := multiple _ _ t
      have a := Abacus.units (n+1-l)
      have l' : w%3≠0 := by unfold w;omega
      rw [Nat.add_mod,Nat.mul_mod,Nat.mul_mod w]
      have f : ∀ i j k : Nat, i%3≠0 → j%3≠0 → k%3≠0 →
          i%3*(j%3)%3*(k%3)%3≠0 := by
        intro i j k a b c
        have r : i%3=1 ∨ i%3=2 := by omega
        have s : j%3=1 ∨ j%3=2 := by omega
        rcases r with r|r <;> rcases s with s|s <;> rw [r,s] <;> omega
      have := f _ _ _ l' a z
      omega

end Rule30.Rotor.Front.Pair.Compass.Sieve
