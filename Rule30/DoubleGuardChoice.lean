import Rule30.DoubleGuardCore

/-!
Two free bits precede each eleven-bit marker. They rule out a match on
the first six intermediate diagonals. The last six are ruled out by the
marker itself.
-/
namespace Rule30.Double.Guard

def first (u i : Nat) := 2*u+i%2

def second (u i : Nat) := 2*H (first u i)+i/2

def can (z : Nat) : Prop :=
  ∀ k : Fin 5, power k.val z % 2^(9-k.val) ≠ 167 >>> k.val

instance (z : Nat) : Decidable (can z) := by unfold can; infer_instance

def accepts (u i : Nat) := first u i % 512 ≠ 167 ∧ can (second u i)

instance (u i : Nat) : Decidable (accepts u i) := by unfold accepts; infer_instance

def choose (u : Nat) : Nat :=
  if accepts u 0 then 0 else if accepts u 1 then 1 else if accepts u 2 then 2 else 3

/-- Supply a small fixed number of unknown bits above a known prefix. -/
theorem extend {x w r : Nat} (h : x%2^w=r) (d : Nat) :
    ∃ u : Fin (2^d), x%2^(w+d)=(r+2^w*u.val)%2^(w+d) := by
  refine ⟨⟨x/2^w%2^d, Nat.mod_lt _ (Nat.two_pow_pos _)⟩, ?_⟩
  change x%2^(w+d)=(r+2^w*(x/2^w%2^d))%2^(w+d)
  rw [Nat.pow_add, ← h, ← Nat.mod_mul, Nat.mod_mod]

/-- Two words differing just in bit zero still differ there after any
number of steps. -/
private theorem last_bit {m t : Nat} (pos : 0<m) (x : Nat) :
    power t (2*x)%2^m ≠ power t (2*x+1)%2^m := by
  intro e
  have b := low_of_more (show 1≤m by omega) e
  have u : power t (2*x) >>> 1=power t (2*x+1) >>> 1 := by
    rw [power_shift,power_shift,show (2*x) >>> 1 = (2*x+1) >>> 1 by
      simp only [Nat.shiftRight_eq_div_pow]; omega]
  rw [Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow] at u
  have bad := power_inj (n:=t) (x:=2*x) (y:=2*x+1) (by omega)
  omega

/-- Ignoring the freely chosen last bit, a possible hit k steps later
requires this overlap in the upper bits. -/
private def blocked (u k : Nat) :=
  power k u % 2^(8-k)=167 >>> (k+1)

private theorem overlap {k x : Nat} (lt : k<5)
    (e : power k x%2^(9-k)=167 >>> k) : blocked (x >>> 1) k := by
  have b := congrArg (fun z => z >>> 1) e
  rw [show 9-k=1+(8-k) by omega,Nat.pow_add] at b
  simp only [Nat.shiftRight_eq_div_pow, Nat.mod_mul_right_div_self] at b
  unfold blocked
  rw [← power_shift,Nat.shiftRight_add]
  simpa only [Nat.shiftRight_eq_div_pow] using b

/-- Among all pairs of different overlap lengths, only steps 3 and 4
can both block an extension. Four extra upper bits cover all gaps. -/
private theorem collision {k j u : Nat} (h : k<j) (lt : j<5)
    (b : blocked u k) (c : blocked u j) : k=3 := by
  have tab : ∀ a b : Fin 5, ∀ v : Fin 16, a.val<b.val →
      power (b.val-a.val) ((167 >>> (a.val+1))+2^(8-a.val)*v.val)%2^(8-b.val)
        = 167 >>> (b.val+1) → a.val=3 := by decide +kernel
  obtain ⟨v,e⟩ := extend b 4
  apply tab ⟨k,by omega⟩ ⟨j,lt⟩ v h
  change power (j-k) ((167 >>> (k+1))+2^(8-k)*v.val)%2^(8-j)=167 >>> (j+1)
  rw [← power_low (show 8-j+2*(j-k)≤8-k+4 by omega) e, ← power_plus,
    show k+(j-k)=j by omega]
  exact c

private theorem options (y : Nat) (safe : power 4 y%32≠10) :
    can (2*H y) ∨ can (2*H y+1) := by
  by_cases a : can (2*H y)
  · exact Or.inl a
  right
  apply Classical.byContradiction
  intro b
  unfold can at a b
  obtain ⟨⟨k,hk⟩,e⟩ := Classical.not_forall.mp a
  obtain ⟨⟨j,hj⟩,f⟩ := Classical.not_forall.mp b
  have ee : power k (2*H y)%2^(9-k)=167 >>> k := Classical.byContradiction e
  have ff : power j (2*H y+1)%2^(9-j)=167 >>> j := Classical.byContradiction f
  have p := overlap hk ee
  have q := overlap hj ff
  rw [show (2*H y) >>> 1 = H y by simp only [Nat.shiftRight_eq_div_pow]; omega] at p
  rw [show (2*H y+1) >>> 1 = H y by simp only [Nat.shiftRight_eq_div_pow]; omega] at q
  rcases Nat.lt_trichotomy k j with lt|rfl|gt
  · rw [collision lt hj p q] at p
    exact safe p
  · exact last_bit (m:=9-k) (t:=k) (by omega) (H y) (ee.trans ff.symm)
  · rw [collision gt hk q p] at q
    exact safe q

private theorem room (u : Nat) :
    (first u 0%512≠167 ∧ power 4 (first u 0)%32≠10) ∨
    (first u 1%512≠167 ∧ power 4 (first u 1)%32≠10) := by
  change (2*u%512≠167 ∧ power 4 (2*u)%32≠10) ∨
    ((2*u+1)%512≠167 ∧ power 4 (2*u+1)%32≠10)
  by_cases e : power 4 (2*u)%32=10
  · right
    constructor
    · intro h
      obtain ⟨v,eq⟩ := extend (show (2*u)%2^9=166 by omega) 4
      have tab : ∀ i : Fin 16, power 4 (166+512*i.val)%32=4 := by decide +kernel
      have f := power_low (show 5+2*4≤9+4 by decide) eq
      have g := tab v
      change power 4 (2*u)%32=power 4 (166+512*v.val)%32 at f
      omega
    · exact fun f => last_bit (m:=5) (t:=4) (by decide) u (e.trans f.symm)
  · exact Or.inl ⟨by omega,e⟩

theorem chosen (u : Nat) : accepts u (choose u) ∧ choose u<4 := by
  have avail : accepts u 0 ∨ accepts u 1 ∨ accepts u 2 ∨ accepts u 3 := by
    rcases room u with ⟨a,b⟩|⟨a,b⟩
    · rcases options _ b with c|c
      · exact Or.inl ⟨a,c⟩
      · exact Or.inr (Or.inr (Or.inl ⟨a,c⟩))
    · rcases options _ b with c|c
      · exact Or.inr (Or.inl ⟨a,c⟩)
      · exact Or.inr (Or.inr (Or.inr ⟨a,c⟩))
  unfold choose
  split
  · exact ⟨by assumption,by decide⟩
  split
  · exact ⟨by assumption,by decide⟩
  split
  · exact ⟨by assumption,by decide⟩
  · exact ⟨by simp_all,by decide⟩

end Rule30.Double.Guard
