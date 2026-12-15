import Rule30.Cascade

/-! For two prescribed traces, the number of distinct tapes anywhere
to their west has a bound independent of the length of the tape. We
charge only the low ticks of the eastern trace before signals can
cross the gap. There is no periodicity or exterior assumption. -/
namespace Rule30.StationCapacity

variable {x y : Row} {b e i : Int} {w H k t : Nat}

def EqualAt (x y : Row) (b : Int) (H : Nat) :=
  ∀ t ≤ H, run x t b = run y t b

def Input (x : Row) (e : Int) (t : Nat) :=
  run x t e || run x t (e+1)

/-- The last argument is the number of unknown interior sites. -/
def lows (x : Row) (e : Int) : Nat → Nat
  | 0 => 0
  | k+1 => lows x e k + if run x k e then 0 else 1

def record (x : Row) (e : Int) : Nat → Nat
  | 0 => 0
  | k+1 => if run x k e then record x e k
            else 2*record x e k + (run x k (e+1)).toNat

theorem cost (x : Row) (e : Int) (w : Nat) : lows x e w ≤ w := by
  induction w with
  | zero => simp [lows]
  | succ w ih => rw [lows]; split <;> omega

theorem bound (x : Row) (e : Int) (w : Nat) : record x e w < 2^lows x e w := by
  induction w with
  | zero => simp [record,lows]
  | succ w ih =>
    rw [record,lows]
    cases h : run x w e with
    | true => exact ih
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.pow_succ]
      cases run x w (e+1) <;> simp [Bool.toNat] <;> omega

theorem EqualAt.count (h : EqualAt x y e H) (l : w ≤ H) : lows x e w = lows y e w := by
  induction w with
  | zero => rfl
  | succ w ih => rw [lows,lows,h w (by omega),ih (by omega)]

private theorem splitBit {a b : Nat} {u v : Bool} (h : 2*a+u.toNat = 2*b+v.toNat) :
    a=b ∧ u=v := by
  cases u <;> cases v <;> simp [Bool.toNat] at h ⊢ <;> omega

theorem EqualAt.decode (h : EqualAt x y e H) (l : w ≤ H)
    (r : record x e w = record y e w) : ∀ t < w, Input x e t = Input y e t := by
  induction w with
  | zero => intro t a; omega
  | succ w ih =>
    have q := h w (by omega)
    rw [record,record,q] at r
    have a : record x e w = record y e w ∧ Input x e w = Input y e w := by
      rw [Input,Input,q]
      split at r
      · rename_i s; simp [s,r]
      · rename_i s; obtain ⟨u,v⟩ := splitBit r; rw [v]; exact ⟨u,rfl⟩
    intro t m
    by_cases j : t=w
    · subst t; exact a.2
    exact ih (by omega) a.1 t (by omega)

theorem EqualAt.left (h : EqualAt x y e H) (r : ∀ t < H, Input x e t = Input y e t)
    (u : t < H) : run x t (e-1) = run y t (e-1) := by
  have a := h (t+1) u
  change (run x t (e-1) ^^ Input x e t) = (run y t (e-1) ^^ Input y e t) at a
  rwa [r t u,Bool.xor_left_inj] at a

theorem EqualAt.cone (h : EqualAt x y e H) (r : ∀ t < H, Input x e t = Input y e t)
    (l : k+t ≤ H) : run x t (e-↑k) = run y t (e-↑k) := by
  induction k generalizing H e with
  | zero => simpa using h t (by omega)
  | succ k ih =>
    have a : EqualAt x y (e-1) (H-1) := fun v m => h.left r (by omega)
    have d : ∀ v < H-1, Input x (e-1) v = Input y (e-1) v := by
      intro v m
      rw [Input,Input,Int.sub_add_cancel,a v (by omega),h v (by omega)]
    rw [show e-↑(k+1:Nat) = e-1-↑k by omega]
    exact ih a d (by omega)

structure Clamps (x y : Row) (b : Int) (w H : Nat) : Prop where
  west : EqualAt x y b H
  east : EqualAt x y (b+↑w+1) H

/-- The common record forces agreement throughout the closed interval. -/
theorem Clamps.inside (c : Clamps x y b w H) (l : w ≤ H)
    (r : record x (b+↑w+1) w = record y (b+↑w+1) w)
    (a : b ≤ i) (d : i ≤ b+↑w+1) (m : t ≤ H) : run x t i = run y t i := by
  induction t generalizing i with
  | zero =>
    by_cases h : i=b
    · subst i; exact c.west _ m
    let k := (b+↑w+1-i).toNat
    have u : EqualAt x y (b+↑w+1) w := fun v p => c.east v (by omega)
    rw [show i=b+↑w+1-↑k by unfold k; omega]
    exact u.cone (c.east.decode l r) (by unfold k; omega)
  | succ t ih =>
    by_cases v : i=b
    · subst i; exact c.west _ m
    by_cases v : i=b+↑w+1
    · subst i; exact c.east _ m
    rw [run,run,step,step,ih (by omega) (by omega) (by omega),
      ih a d (by omega),ih (by omega) (by omega) (by omega)]

/-- Includes the entire reachable part of the western half-line. -/
theorem Clamps.agree (c : Clamps x y b w H) (l : w ≤ H)
    (r : record x (b+↑w+1) w = record y (b+↑w+1) w)
    (m : t ≤ H) (a : b-↑(H-t) ≤ i) (d : i ≤ b+↑w+1) :
    run x t i = run y t i := by
  by_cases u : b ≤ i
  · exact c.inside l r u d m
  have q : ∀ v < H, Input x b v = Input y b v := by
    intro v p
    rw [Input,Input,c.west v (by omega),c.inside l r (by omega) (by omega) (by omega)]
  rw [show i=b-↑(b-i).toNat by omega]
  exact c.west.cone q (by omega)

/-- Distinct physical states can be witnessed at any site and time
in the indicated region, potentially different for each pair. -/
def Distinct (f : Nat → Row) (n : Nat) (b : Int) (w H : Nat) :=
  ∀ i j, i < j → j < n → ∃ t : Nat, ∃ s : Int, t ≤ H ∧
    b-↑(H-t) ≤ s ∧ s ≤ b+↑w+1 ∧ run (f i) t s ≠ run (f j) t s

private theorem collide {n : Nat} {f : Nat → Row}
    (common : ∀ j < n, EqualAt (f j) (f 0) (b+↑w+1) w)
    (h : 2^lows (f 0) (b+↑w+1) w < n) :
    ∃ i j, i < j ∧ j < n ∧ record (f i) (b+↑w+1) w=record (f j) (b+↑w+1) w := by
  let e := b+↑w+1
  let m := 2^lows (f 0) e w
  let g := fun i => if i<n then record (f i) e w else 0
  have small (i : Nat) : g i < m := by
    unfold g m e
    split
    · rename_i h
      rw [←(common i h).count (Nat.le_refl w)]
      exact bound _ _ _
    exact Nat.two_pow_pos _
  obtain ⟨i,j,u,v,s⟩ := Cascade.duplicate m g small
  have a : i < n := by change m<n at h; omega
  have d : j < n := by change m<n at h; omega
  simp only [g,if_pos a,if_pos d] at s
  exact ⟨i,j,u,d,s⟩

theorem capacity {n : Nat} {f : Nat → Row} (l : w ≤ H)
    (common : ∀ j < n, Clamps (f j) (f 0) b w H)
    (different : Distinct f n b w H) :
    n ≤ 2^lows (f 0) (b+↑w+1) w := by
  apply Nat.le_of_not_gt
  intro h
  obtain ⟨i,j,u,d,s⟩ := collide (f:=f) (b:=b) (w:=w) (fun j r t k => (common j r).east t (by omega)) h
  have a : i < n := by omega
  have c : Clamps (f i) (f j) b w H :=
    ⟨fun t q => ((common i a).west t q).trans ((common j d).west t q).symm,
     fun t q => ((common i a).east t q).trans ((common j d).east t q).symm⟩
  obtain ⟨t,z,r,p,q,o⟩ := different i j u d
  exact o (c.agree l s r p q)

theorem bits {n : Nat} {f : Nat → Row} (l : w ≤ H)
    (common : ∀ j < 2^n, Clamps (f j) (f 0) b w H)
    (different : Distinct f (2^n) b w H) :
    n ≤ lows (f 0) (b+↑w+1) w ∧ n ≤ w := by
  have a := capacity l common different
  have t : n ≤ lows (f 0) (b+↑w+1) w := by
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp a
  exact ⟨t,Nat.le_trans t (cost _ _ _)⟩

/-- Full-time version with no bound on the location of a read. -/
theorem unbounded {n : Nat} {f : Nat → Row}
    (common : ∀ j < n, ∀ H, Clamps (f j) (f 0) b w H)
    (different : ∀ i j, i < j → j < n → ∃ t : Nat, ∃ s : Int, s ≤ b+↑w+1 ∧
      run (f i) t s ≠ run (f j) t s) :
    n ≤ 2^lows (f 0) (b+↑w+1) w := by
  apply Nat.le_of_not_gt
  intro h
  obtain ⟨i,j,u,d,s⟩ := collide (f:=f) (b:=b) (w:=w) (fun j r t k => (common j r w).east t k) h
  have a : i < n := by omega
  obtain ⟨t,z,p,o⟩ := different i j u d
  let H := t+w+(b-z).toNat
  have c : Clamps (f i) (f j) b w H :=
    ⟨fun v q => ((common i a H).west v q).trans ((common j d H).west v q).symm,
     fun v q => ((common i a H).east v q).trans ((common j d H).east v q).symm⟩
  exact o (c.agree (by unfold H; omega) s (by unfold H; omega) (by unfold H; omega) p)

end Rule30.StationCapacity
