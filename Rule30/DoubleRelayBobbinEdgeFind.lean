import Rule30.DoubleRelayBobbinEdge

/-! The transitions of the phase-zero bit suffice to locate every
generated decision and return. The predicates on the sampled stream
use no source queue, round number, counter or predicted dates. -/
namespace Rule30.DoubleRelay.Bobbin.Eight.Edge
set_option Elab.async false

def Rise (x : Nat → Bool) (t : Nat) :=
  8≤t ∧ t%8=0 ∧ x (t-8)=false ∧ x t=true
def Fall (x : Nat → Bool) (t : Nat) :=
  8≤t ∧ t%8=0 ∧ x (t-8)=true ∧ x t=false
def Edges (x : Nat → Bool) (t u : Nat) :=
  Rise x t ∧ Fall x u ∧ t<u ∧ ∀v,t<v → v<u → ¬Fall x v

def middle (n k : Nat) := clock grow n k+8*value grow n k

variable {n : Nat} {x : Nat → Bool}

theorem interval (h : 0<n) (t : Nat) (l : 0<t) :
    ∃k,clock grow n k<t ∧ t≤clock grow n (k+1) := by
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases z : t=0
    · subst t
      exact ⟨0,by change 0<1;decide,by rw [clock,clock,value];omega⟩
    obtain ⟨k,a,b⟩ := ih (by omega)
    by_cases u : t<clock grow n (k+1)
    · exact ⟨k,by omega,u⟩
    have := positive n (k+1) h
    exact ⟨k+1,by omega,by rw [clock];omega⟩

theorem within (h : 0<n) (g : Trace n x) (k t : Nat)
    (l : clock grow n k<t) (r : t≤clock grow n (k+1)) (a : t%8=0) :
    (Rise x t ↔ t=clock grow n (k+1)) ∧ (Fall x t ↔ t=middle n k) := by
  have z := aligned grow n k
  have u := positive n k h
  have f := r
  rw [clock] at f
  have p := block g k (t-8-clock grow n k) (by omega) (by omega)
  rw [Nat.add_sub_of_le (by omega)] at p
  by_cases e : t=clock grow n (k+1)
  · have y := block g (k+1) 0 (by have := positive n (k+1) h;omega) (by decide)
    rw [Nat.add_zero,←e] at y
    have v := positive n (k+1) h
    rw [clock] at e
    simp only [Rise,Fall,middle,p,y,clock,decide_eq_true_eq,decide_eq_false_iff_not]
    omega
  have q := block g k (t-clock grow n k) (by rw [clock] at e;omega) (by omega)
  rw [Nat.add_sub_of_le (by omega)] at q
  rw [clock] at e
  simp only [Rise,Fall,middle,p,q,clock,decide_eq_true_eq,decide_eq_false_iff_not]
  omega

theorem rising (h : 0<n) (g : Trace n x) (t : Nat) :
    Rise x t ↔ ∃k,t=clock grow n (k+1) := by
  constructor
  · intro e
    obtain ⟨k,l,r⟩ := interval h t (by have := e.1;omega)
    exact ⟨k,(within h g k t l r e.2.1).1.mp e⟩
  rintro ⟨k,rfl⟩
  have u := positive n k h
  exact (within h g k _ (by rw [clock];omega) (Nat.le_refl _) (aligned ..)).1.mpr rfl

theorem falling (h : 0<n) (g : Trace n x) (t : Nat) :
    Fall x t ↔ ∃k,t=middle n k := by
  constructor
  · intro e
    obtain ⟨k,l,r⟩ := interval h t (by have := e.1;omega)
    exact ⟨k,(within h g k t l r e.2.1).2.mp e⟩
  rintro ⟨k,rfl⟩
  have u := positive n k h
  have a := aligned grow n k
  exact (within h g k _ (by rw [middle];omega) (by rw [middle,clock];omega)
    (by rw [middle];omega)).2.mpr rfl

theorem edges (h : 0<n) (g : Trace n x) (t u : Nat) :
    Edges x t u ↔ ∃k,t=clock grow n (k+1) ∧ u=middle n (k+1) := by
  constructor
  · rintro ⟨a,b,c,d⟩
    obtain ⟨k,rfl⟩ := (rising h g _).mp a
    have z := positive n (k+1) h
    have e : u≤middle n (k+1) := by
      apply Nat.le_of_not_gt
      intro e
      exact d _ (by rw [middle];omega) e ((falling h g _).mpr ⟨_,rfl⟩)
    have f : u≤clock grow n (k+1+1) := by
      rw [middle] at e
      rw [clock]
      omega
    exact ⟨k,rfl,(within h g _ _ c f b.2.1).2.mp b⟩
  rintro ⟨k,rfl,rfl⟩
  have z := positive n (k+1) h
  refine ⟨(rising h g _).mpr ⟨_,rfl⟩,(falling h g _).mpr ⟨_,rfl⟩,
    by rw [middle];omega,fun v a b c => ?_⟩
  have l : v≤clock grow n (k+1+1) := by
    rw [middle] at b
    rw [clock]
    omega
  have e := (within h g _ _ a l c.2.1).2.mp c
  exact (Nat.ne_of_lt b) e

end Rule30.DoubleRelay.Bobbin.Eight.Edge
