import Rule30.TransitRich

/-!
The number of cycles of the shift register can be used instead of
the length of one orbit. Each ordinary cycle decomposes into at most
k classes when the register is advanced in strides of k.
-/
namespace Rule30.Transit.Capacity
open Arithmetic

/-- The shifts of these b waves collectively include all k-bit seeds. -/
def Family (k b : Nat) (v : Nat → Tape) : Prop :=
  (∀ i, i < b → Wave (v i) k) ∧
    ∀ x : Nat, x < 2^k → ∃ i t, i < b ∧ ∀ j, j < k → x.testBit j = v i (t+j)

private theorem package_lt {i j m n : Nat} (a : i < m) (b : j < n) :
    i*n+j < m*n := by
  have h := Nat.mul_le_mul_right n a
  rw [Nat.succ_mul] at h
  omega

private theorem unpack {i j a b n : Nat} (u : a < n) (v : b < n)
    (e : i*n+a = j*n+b) : i = j ∧ a = b := by
  have l : ¬ i < j := fun p => by have := package_lt p u;omega
  have r : ¬ j < i := fun p => by have := package_lt p v;omega
  have same : i = j := by omega
  rw [same] at e
  exact ⟨same,Nat.add_left_cancel e⟩

/-- If every strided family omits some m-bit word at each offset,
covering all seeds takes at least this many ordinary cycles. -/
theorem cover_bound {k b m : Nat} {v : Nat → Tape} (hk : 2 < k)
    (f : Family k b v) (h : ∀ i, i < b → Avoid (rows (v i) k) m) :
    2^k ≤ b*k*cap m k := by
  classical
  have existsCode (i s : Nat) :
      ∃ z : Nat → Nat, i < b → (∀ t, z t < cap m k) ∧
        ∀ t u, z t = z u → Matches k (atOffset (rows (v i) k) t s)
          (atOffset (rows (v i) k) u s) := by
    by_cases lt : i < b
    · obtain ⟨z,p,q⟩ := encode (h i lt) k s
      exact ⟨z,fun _ => ⟨fun t => p t trivial,fun t u => q t u trivial trivial⟩⟩
    · exact ⟨fun _ => 0,fun a => False.elim (lt a)⟩
  let C (i s : Nat) := Classical.choose (existsCode i s)
  have sel (x : Nat) := f.2 (x%2^k) (Nat.mod_lt _ (Nat.pow_pos (by decide : 0 < 2)))
  let I (x : Nat) := Classical.choose (sel x)
  let T (x : Nat) := Classical.choose (Classical.choose_spec (sel x))
  have act (x : Nat) : I x < b ∧ ∀ j, j < k → (x%2^k).testBit j = v (I x) (T x+j) :=
    Classical.choose_spec (Classical.choose_spec (sel x))
  let S (x : Nat) := T x % k
  let Q (x : Nat) := T x / k
  let L (x : Nat) := C (I x) (S x) (Q x)
  have pos (x : Nat) : S x < k := Nat.mod_lt _ (by omega)
  have low (x : Nat) : L x < cap m k :=
    ((Classical.choose_spec (existsCode (I x) (S x))) (act x).1).1 _
  let R (x : Nat) := (I x*k+S x)*cap m k+L x
  have upper (x : Nat) : R x < b*k*cap m k :=
    package_lt (package_lt (act x).1 (pos x)) (low x)
  obtain ⟨x,y,lt,le,e⟩ := Cascade.duplicate _ R upper
  obtain ⟨a,d⟩ := unpack (low x) (low y) e
  obtain ⟨ix,sx⟩ := unpack (pos x) (pos y) a
  have same : Matches k (atOffset (rows (v (I x)) k) (Q x) (S x))
      (atOffset (rows (v (I x)) k) (Q y) (S x)) := by
    apply ((Classical.choose_spec (existsCode (I x) (S x))) (act x).1).2
    change C (I x) (S x) (Q x) = C (I y) (S y) (Q y) at d
    rwa [← ix, ← sx] at d
  have word (i j : Nat) (hi : i < 2^k) (hj : j < k) :
      i.testBit j = atOffset (rows (v (I i)) k) (Q i) (S i) j := by
    have step : T i = S i + Q i*k := by unfold S Q; rw [Nat.mul_comm,Nat.mod_add_div]
    have t := (act i).2 j hj
    rw [Nat.mod_eq_of_lt hi] at t
    unfold atOffset rows
    rw [t,show T i+j=S i+j+Q i*k by omega]
  apply Nat.le_of_not_gt
  intro bad
  have hy : y < 2^k := by omega
  apply (Nat.ne_of_lt lt)
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases ok : j < k
  · rw [word x j (by omega) ok,word y j hy ok,← ix,← sx]
    exact same j ok
  · have u := Nat.lt_of_lt_of_le hy
      (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_not_gt ok))
    rw [Nat.testBit_lt_two_pow u,Nat.testBit_lt_two_pow (Nat.lt_trans lt u)]

def FewCycles : Prop :=
  ∀ m, ∃ k b v, 2 < k ∧ Family k b v ∧ b*k*cap m k < 2^k

theorem few_physical (h : FewCycles) : Physical := by
  apply physical_iff_states.mpr
  intro m
  obtain ⟨k,b,v,hk,f,lt⟩ := h m
  have full : ∃ i, i < b ∧ ∃ s, ∀ a, ∃ t, Matches m a (atOffset (rows (v i) k) t s) := by
    apply Classical.byContradiction
    intro no
    apply Nat.not_lt_of_le (cover_bound (m:=m) hk f _) lt
    intro i hi s
    apply Classical.byContradiction
    intro all
    apply no
    refine ⟨i,hi,s,fun a => ?_⟩
    apply Classical.byContradiction
    intro bad
    exact all ⟨a,fun t p => bad ⟨t,p⟩⟩
  obtain ⟨i,hi,s,p⟩ := full
  let u : Tape := fun j => v i (s+j)
  have r : Wave u k := by
    intro j
    unfold u
    simp only [← Nat.add_assoc]
    exact f.1 i hi _
  let N := m+2*2^k
  refine ⟨cut u N,fun y => ?_⟩
  obtain ⟨t,a⟩ := p y.val
  obtain ⟨l,j,e⟩ := r.reduce hk t
  refine ⟨l,fun z hz => ?_⟩
  rw [r.inside N l z (by unfold N;omega),← e]
  unfold u
  rw [← Nat.add_assoc]
  exact a z hz

end Rule30.Transit.Capacity
