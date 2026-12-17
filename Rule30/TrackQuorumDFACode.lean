import Rule30.TrackQuorumDFARank

/-! Realize any waiting-state transition graph in a checked tree.
Unused names can be padded with a direct descent. A second exiting
edge may be replaced by any waiting destination. This only enlarges
the set of paths that can wait throughout a block. -/
namespace Rule30.TrackQuorum.DFA.Five
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

variable {α : Type} {M : Reader α} {pool : List α}

def tabulate (a : Nat → Nat) : V := ⟨a 1,a 2,a 3,a 4,a 5⟩

theorem index (a : Nat → Nat) {i : Nat} (l : Label i) :
    (tabulate a).atState i=a i := by
  rcases labels l with rfl|rfl|rfl|rfl|rfl <;> rfl

theorem skeleton (cap : Covers M pool) (l : pool.length≤5) :
    ∃r∈representatives,∃f : α → Nat,
      (∀x,Live M x → Label (f x)) ∧
      (∀x y,Live M x → Live M y → f x=f y → x=y) ∧
      (∀x,Live M x → ∃b,Live M (M.step x b) → r.atState (f x)=f (M.step x b)) := by
  classical
  obtain ⟨k,a,j,g⟩ := ranking cap l
  have select (i : Nat) : ∃z : Nat,(Label i → z<i) ∧
      ∀x,Live M x → k x=i → ∃b,Live M (M.step x b) → z=k (M.step x b) := by
    by_cases d : ∃x,Live M x ∧ k x=i
    · obtain ⟨x,h,rfl⟩ := d
      obtain ⟨b,v⟩ := g x h
      by_cases w : Live M (M.step x b)
      · refine ⟨_,fun _ => v w,fun y t e => ?_⟩
        rw [j y x t h e]
        exact ⟨b,fun _ => rfl⟩
      refine ⟨0,fun m => m.1,fun y t e => ?_⟩
      rw [j y x t h e]
      exact ⟨b,fun u => False.elim (w u)⟩
    exact ⟨0,fun m => m.1,fun x t e => False.elim (d ⟨x,t,e⟩)⟩
  let w := fun i => Classical.choose (select i)
  have h (i : Nat) := Classical.choose_spec (select i)
  obtain ⟨r,m,z,b,c,u⟩ := rename (tabulate w)
    (fun i t => by rw [index w t];exact (h i).1 t)
  refine ⟨r,m,fun x => z.atState (k x),fun x t => b _ (a x t),
    fun x y t v e => j x y t v (u _ _ (a x t) (a y v) e),?_⟩
  intro x t
  obtain ⟨s,d⟩ := (h (k x)).2 x t rfl
  refine ⟨s,fun v => ?_⟩
  rw [←c _ (a x t),index w (a x t)]
  exact congrArg z.atState (d v)

def decimal (a : Nat → Nat) := a 1+10*a 2+100*a 3+1000*a 4+10000*a 5

theorem decimals (a : Nat → Nat) (d : ∀i,a i<10) :
    decimal a<span ∧ ∀i,Label i → digit (decimal a) i=a i := by
  have a₁ := d 1
  have a₂ := d 2
  have a₃ := d 3
  have a₄ := d 4
  have a₅ := d 5
  refine ⟨by unfold decimal span;omega,fun i l => ?_⟩
  rcases labels l with rfl|rfl|rfl|rfl|rfl <;>
    simp only [digit,Nat.reduceSub,Nat.reducePow,decimal] <;> omega

theorem compile (cap : Covers M pool) (l : pool.length≤5) :
    ∃p∈representatives,∃u,u<span ∧ ∃f : α → Nat,
      (∀x,Live M x → Label (f x)) ∧
      (∀x b,Live M x → Live M (M.step x b) → Edge p u (f x) b.toNat (f (M.step x b))) := by
  classical
  obtain ⟨p,m,f,a,j,g⟩ := skeleton cap l
  have select (i : Nat) : ∃z : Nat,z<10 ∧
      ∀x b,Live M x → f x=i → Live M (M.step x b) →
        ((z/5=b.toNat ∧ p.atState i=f (M.step x b)) ∨
         (z/5=1-b.toNat ∧ z%5+1=f (M.step x b))) := by
    by_cases d : ∃x,Live M x ∧ f x=i
    · obtain ⟨x,h,rfl⟩ := d
      obtain ⟨b,v⟩ := g x h
      have free : ∃r : Nat,Label r ∧ (Live M (M.step x (!b)) → r=f (M.step x (!b))) := by
        by_cases w : Live M (M.step x (!b))
        · exact ⟨_,a _ w,fun _ => rfl⟩
        exact ⟨1,⟨by decide,by decide⟩,fun t => False.elim (w t)⟩
      obtain ⟨r,c,w⟩ := free
      unfold Label at c
      refine ⟨5*b.toNat+(r-1),by cases b <;> simp only [Bool.toNat_true,Bool.toNat_false] <;>
        omega,fun y s t e => ?_⟩
      rw [j y x t h e]
      intro q
      by_cases z : s=b
      · subst s
        exact .inl ⟨by cases b <;> simp only [Bool.toNat_true,Bool.toNat_false] <;> omega,v q⟩
      have z' : s=(!b) := by cases s <;> cases b <;> simp_all
      subst s
      right
      rw [←w q]
      cases b <;> simp only [Bool.not_true,Bool.not_false,Bool.toNat_true,Bool.toNat_false] <;> omega
    exact ⟨0,by decide,fun x _ t e => False.elim (d ⟨x,t,e⟩)⟩
  let w := fun i => Classical.choose (select i)
  have h (i : Nat) := Classical.choose_spec (select i)
  obtain ⟨b,c⟩ := decimals w (fun i => (h i).1)
  refine ⟨p,m,_,b,f,a,fun x s t v => ?_⟩
  rw [Edge,c _ (a x t)]
  exact (h (f x)).2 x s t rfl v

end Rule30.TrackQuorum.DFA.Five
