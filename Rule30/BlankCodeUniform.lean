import Rule30.BlankCodeDeadline

/-!
Explicit settling time for the first differing ray at a given lag.
All parameters are independent of the seed's arbitrary eastern data.
-/
namespace Rule30.BlankCode

variable {m n t : Nat} {w x y : Row} {b d : Int}

variable {h u v : Nat} {j : Int}

theorem Switch.latched (s : Switch x h t j) (late : t+h+1≤u) :
    rim x u (j+1)=true := by
  have hit : ∃i, t≤i ∧ i≤t+h ∧ rim x i j=true := by
    cases e : rim x t j
    · exact ⟨t+h,by omega,by omega,by rw [s.flip (by omega),e];rfl⟩
    · exact ⟨t,by omega,by omega,e⟩
  obtain ⟨i,l,r,k⟩ := hit
  have q : i+1≤u := by omega
  clear late
  induction q with
  | refl => rw [s.set l,k,Bool.true_or]
  | step h ih => rw [s.set (Nat.le_trans (Nat.le_succ_of_le l) h),ih,Bool.or_true]

def cutoff (h : Nat) := h*limit h+1

theorem cutoff.mono {l : Nat} (e : h≤l) : cutoff h≤cutoff l := by
  apply Nat.succ_le_succ
  apply Nat.mul_le_mul e
  apply Nat.add_le_add _ (by omega)
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem settled (a : Center.Edge x b) (p : 0<h) :
    ∃j, b≤j ∧ j<b+↑(limit h) ∧ Switch x h (cutoff h) j ∧
      ∀u, cutoff h≤u → rim x u (j+1)=true := by
  obtain ⟨j,l,r,⟨v,g⟩,no⟩ := last p a
  let n := (j-b).toNat
  have e : b+↑n=j := by unfold n;omega
  have earlier : Matches x h (h*n) j := by
    have w := ready a p n (v:=v) (by rwa [e])
    rwa [e] at w
  have s : Switch x h (h*n) j := by
    refine ⟨fun _ l => earlier.later l,fun u l eq => ?_⟩
    exact no u ((earlier.later l).extend eq)
  have bound : h*n+h+1≤cutoff h := by
    unfold cutoff
    rw [←Nat.mul_succ]
    exact Nat.succ_le_succ (Nat.mul_le_mul_left h (by omega))
  exact ⟨j,l,r,⟨fun u l => s.past u (by omega),fun u l => s.changes u (by omega)⟩,
    fun u l => s.latched (by omega)⟩

theorem exclude_at (a : Center.Edge x b) (p : 0<h) (l : cutoff h≤u) (k : Nat)
    (wide : 2≤m) (used : Used m w) (c : Tiled m w (run x u)) :
    ¬Tiled m w (run x (u+h*(2*k+1))) := by
  intro e
  obtain ⟨j,_,_,s,on⟩ := settled a p
  obtain ⟨_,f⟩ := used.first
  have v : Tiled m w (rim x u) := c.shift u
  have z : Tiled m w (rim x (u+h*(2*k+1))) := e.shift (u+h*(2*k+1):Nat)
  exact blocked wide f v z (edge a _) (edge a _) j (s.earlier l _)
    (s.odd l k) (on _ l) (on _ (by omega))

theorem even_step (a : Center.Edge x b) (n : Nat) (l : cutoff (2^n)≤u)
    (wide : 2≤m) (used : Used m w) (c : Tiled m w (run x u))
    (e : Tiled m w (run x v)) (ih : ∃k, v=u+2^n*k) : ∃k, v=u+2^(n+1)*k := by
  obtain ⟨k,hk⟩ := ih
  by_cases even : k=2*(k/2)
  · refine ⟨k/2,?_⟩
    rw [hk,Nat.pow_succ,Nat.mul_assoc,←even]
  have bad := exclude_at a (Nat.two_pow_pos _) l (k/2) wide used c
  rw [←show k=2*(k/2)+1 by omega,←hk] at bad
  exact False.elim (bad e)


/-- The same numerical bound works simultaneously for each seed
with a first high, every width and every nonblank tile. -/
theorem uniformPhase (a : Center.Edge x b) (n : Nat) (l : cutoff (2^n)≤u) (r : u≤v)
    (wide : 2≤m) (used : Used m w) (c : Tiled m w (run x u))
    (e : Tiled m w (run x v)) : ∃k, v=u+2^(n+1)*k := by
  induction n with
  | zero =>
    exact even_step a _ l wide used c e ⟨v-u,by simp;omega⟩
  | succ n ih =>
    exact even_step a _ l wide used c e (ih (Nat.le_trans
      (cutoff.mono (Nat.pow_le_pow_right (by decide) (Nat.le_succ n))) l))

theorem congruent (a : Center.Edge x b) (n : Nat)
    (l : cutoff (2^n)≤u) (r : cutoff (2^n)≤v)
    (wide : 2≤m) (used : Used m w) (c : Tiled m w (run x u))
    (e : Tiled m w (run x v)) : u%2^(n+1)=v%2^(n+1) := by
  rcases Nat.le_total u v with le|le
  · obtain ⟨k,rfl⟩ := uniformPhase a n l le wide used c e
    rw [Nat.add_mul_mod_self_left]
  obtain ⟨k,rfl⟩ := uniformPhase a n r le wide used e c
  rw [Nat.add_mul_mod_self_left]

end Rule30.BlankCode
