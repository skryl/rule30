import Rule30.RingCompile

/-!
The initial tape blocks for distinct commands can be made disjoint.
Padding costs no extra control data. A blank instruction reads 10
and leaves the state unchanged.
-/
namespace Rule30.RingScan

def skip : Op := ⟨false,false⟩

def spread (h : Nat) (c : Code) : Code := fun i =>
  if i%h=0 then c (i/h) else skip

variable {j p k i m n h : Nat} {s : Source} {c : Code}

theorem launched (a : 0<h) (c : Code) (k : Nat) : spread h c (k*h)=c k := by
  simp [spread,Nat.mul_div_cancel k a]

theorem spacer (a : k*h<i) (b : i<(k+1)*h) (c : Code) : spread h c i=skip := by
  apply if_neg
  intro e
  have u := Nat.div_add_mod i h
  rw [e,Nat.add_zero,Nat.mul_comm] at u
  by_cases v : i/h≤k
  · have z := Nat.mul_le_mul_right h v
    omega
  have z := Nat.mul_le_mul_right h (show k+1≤i/h by omega)
  omega

theorem spaced (a : 0<h) (c : Code) (k : Nat) : fold (spread h c) (k*h)=fold c k := by
  induction k with
  | zero => rw [Nat.zero_mul];rfl
  | succ k ih =>
    have f (i : Nat) (lo : k*h<i) (hi : i≤(k+1)*h) :
        fold (spread h c) i=fold c (k+1) := by
      induction i with
      | zero => omega
      | succ i e =>
        by_cases q : i=k*h
        · subst i;rw [fold,launched a,ih,fold]
        rw [fold,spacer (k:=k) (by omega) (by omega),e (by omega) (by omega)]
        simp [skip,Op.doIt]
    exact f _ (by rw [Nat.succ_mul];omega) (by omega)

theorem pulse (a : 0<h) (c : Code) (k : Nat) :
    fold (spread h c) (k*h+1)=fold c (k+1) := by
  rw [fold,launched a,spaced a];rfl

def spot (j p h k : Nat) := loc j p (k*h)

def stepSize (t p : Nat) := t/p+1

theorem stride (t : Nat) (a : 0<p) (j k : Nat) :
    spot j p (stepSize t p) k+1+2*t<spot j p (stepSize t p) (k+1) := by
  have b := Nat.div_add_mod t p
  have c := Nat.mod_lt t a
  unfold spot loc stepSize
  rw [Nat.succ_mul k,Nat.mul_add (2*p),Nat.mul_assoc 2 p (t/p+1),Nat.mul_succ p]
  omega

theorem fitting (t : Nat) (hm : m≤p) : m*stepSize t p≤t+m := by
  have a := Nat.mul_le_mul_right (t/p) hm
  have b := Nat.div_add_mod t p
  rw [stepSize,Nat.mul_succ]
  omega

theorem real_write {x : Tape} {a b : Code} (hp : 0<p)
    (eq : ∀ k<m, i=loc j p k ∨ i=loc j p k+1 → a k=b k) :
    write x j p a m i=write x j p b m i := by
  induction m with
  | zero => rfl
  | succ m ih =>
    by_cases h : i=loc j p m ∨ i=loc j p m+1
    · rcases h with e|e
      · rw [e,(encoded _ _ hp a (Nat.lt_succ_self m)).1,
          (encoded _ _ hp b (Nat.lt_succ_self m)).1,eq m (by omega) (.inl e)]
      rw [e,(encoded _ _ hp a (Nat.lt_succ_self m)).2,
        (encoded _ _ hp b (Nat.lt_succ_self m)).2,eq m (by omega) (.inr e)]
    rw [write,write,replace,replace,if_neg (by omega),if_neg (by omega),replace,replace,
        if_neg (by omega),if_neg (by omega)]
    exact ih (fun k hk => eq _ (by omega))

theorem isolated {x : Tape} {a b : Code} (hp : 0<p)
    (eq : ∀ k<m, i=spot j p h k ∨ i=spot j p h k+1 → a k=b k) :
    write x j p (spread h a) (m*h) i=write x j p (spread h b) (m*h) i := by
  apply real_write hp
  intro l lt e
  by_cases z : l%h=0
  · have u := Nat.div_add_mod l h
    rw [z,Nat.add_zero,Nat.mul_comm] at u
    have v : l/h<m := by
      apply Nat.lt_of_not_le
      intro c
      have w := Nat.mul_le_mul_right h c
      omega
    rw [spread,spread,if_pos z,if_pos z,eq _ v (by unfold spot;rw [u];exact e)]
  rw [spread,spread,if_neg z,if_neg z]

namespace Setup
variable (g : Setup)
noncomputable def strideAt (n : Nat) := stepSize (g.pass n) (g.src.size n)

noncomputable def codeword (n j : Nat) (c : Code) (m : Nat) :=
  g.compile n j (spread (g.strideAt n) c) (m*g.strideAt n)

noncomputable def place (n j k : Nat) := spot j (g.src.size n) (g.strideAt n) k

theorem separate (n j k : Nat) : g.place n j k+1+2*g.pass n<g.place n j (k+1) :=
  stride _ (ring _ n).least.1 _ _

theorem blocks {a b : Code} (n j m i : Nat)
    (eq : ∀ k<m,g.place n j k≤i → i≤g.place n j k+1+2*g.pass n → a k=b k) :
    g.codeword n j a m i=g.codeword n j b m i := by
  apply local_steps
  intro r l h
  apply isolated (ring _ _).least.1
  intro k lt f
  apply eq k lt <;> unfold place <;> omega

theorem physical (d : g.src.Doubles n) (lo : g.start≤n)
    (hm : m≤n) (hp : m≤g.src.size n) :
    ∃ j,g.src.edge (n+1)+2≤j ∧ j<g.src.edge (n+1)+2+4*g.src.size n ∧
      g.src.Trigger n j ∧ ∀ (c : Code) (k : Nat),k<m →
       let x := g.codeword n j c m
       let i := g.place n j k
       atTime x (g.tick n) i=(c k).left ∧ atTime x (g.tick n) (i+1)=(c k).right ∧
       atTime x (g.tick (n+1)) i=(!(c k).left) ∧
       atTime x (g.tick (n+1)) (i+1)=fold c (k+1) := by
  obtain ⟨j,a,b,t,f⟩ := g.execute d
  refine ⟨j,a,b,t,?_⟩
  intro c k lt
  have z := fitting (g.pass n) hp
  have q : m*g.strideAt n≤3*n+3 := by
    unfold pass at z
    unfold strideAt pass
    omega
  have v : 0<g.strideAt n := by exact Nat.succ_pos _
  have r := f (spread (g.strideAt n) c) _ q _ (Nat.mul_lt_mul_of_pos_right lt v)
  dsimp only at r
  rw [launched v,pulse v] at r
  exact r

theorem arbitrary (m : Nat) :
    ∃ n,g.src.Doubles n ∧ g.start≤n ∧ m≤n ∧ m≤g.src.size n := by
  let k := m+g.start
  have a (r : Nat) : r≤g.src.stage r := by
    induction r with
    | zero => omega
    | succ r ih => have := later g.src r;omega
  obtain ⟨b,d⟩ := rank g.src k
  have e := a k
  have f := Nat.lt_two_pow_self (n:=k)
  refine ⟨_,d,?_,?_,?_⟩ <;> unfold k at * <;> omega

end Setup
end Rule30.RingScan
