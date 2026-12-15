import Rule30.QuickStopFreeSpanBoard

/-! A boundary between permanent waiting and arbitrarily late breaks. -/
namespace Rule30.Quick.Stop.Free.Port.Span

variable {x y z : Row} {n m t i j k : Nat}

/-- The primed row is a partial prescription through site 20+n.
Keep arbitrarily high levels of the given relation consistent with it. -/
def Rich (x : Row) (n : Nat) (goal : Row → Nat → Prop := Fast) :=
  ∀m,∃y k,m≤k ∧ goal y k ∧ Prefix x y n

def Unlimited := ∀k,∃x,Fast x k

def Boundary (x : Row) :=
  Primed x ∧ (∀k,issued x k=false) ∧
    ∀n,∃w k,Prefix x (code.row w) n ∧ Fast (code.row w) k

theorem Prefix.symm (p : Prefix x y n) : Prefix y x n :=
  fun j h => (p j h).symm

theorem Prefix.trans (p : Prefix x y n) (q : Prefix y z n) : Prefix x z n :=
  fun j h => (p j h).trans (q j h)

theorem Prefix.trim (p : Prefix x y n) (l : m≤n) : Prefix x y m :=
  fun j h => p j (by omega)

theorem Prefix.more (p : Prefix x y n) (h : x (21+↑n)=y (21+↑n)) :
    Prefix x y (n+1) := by
  intro j u
  by_cases f : j<21+↑n
  · exact p j f
  rwa [show j=21+↑n by omega]

theorem Prefix.prime (p : Prefix x y n) (a : Primed x) : Primed y := by
  refine ⟨fun j => (p (-↑j) (by omega)).symm.trans (a.1 j),?_⟩
  rw [←a.2]
  apply Twenty.equal_mod
  intro j l
  rw [low_bit _ (by omega),low_bit _ (by omega),move,move,p _ (by omega)]

variable {goal : Row → Nat → Prop}

theorem Rich.child (r : Rich x n goal) : ∃y,Rich y (n+1) goal ∧ Prefix x y n := by
  obtain ⟨a,_,_,_,pa⟩ := r 0
  by_cases good : Rich a (n+1) goal
  · exact ⟨a,good,pa⟩
  unfold Rich at good
  obtain ⟨m,limit⟩ := Classical.not_forall.mp good
  have other {z : Row} {k : Nat} (b : m≤k) (f : goal z k) (q : Prefix x z n) :
      a (21+↑n)≠z (21+↑n) :=
    fun e => limit ⟨z,k,b,f,(pa.symm.trans q).more e⟩
  obtain ⟨y,i,l,h,p⟩ := r m
  refine ⟨y,?_,p⟩
  intro s
  obtain ⟨z,k,d,f,q⟩ := r (m+s)
  refine ⟨z,k,by omega,f,(p.symm.trans q).more ?_⟩
  have u := other l h p
  have v := other (by omega : m≤k) f q
  cases e : a (21+↑n) <;> simp [e] at u v <;> rw [u,v]

noncomputable def path (h : Rich master 0 goal) : (n : Nat) → {x : Row // Rich x n goal}
  | 0 => ⟨master,h⟩
  | n+1 => ⟨Classical.choose (path h n).2.child,
             (Classical.choose_spec (path h n).2.child).1⟩

theorem adjacent (h : Rich master 0 goal) (n : Nat) :
    Prefix (path h n).val (path h (n+1)).val n := by
  rw [path]
  exact (Classical.choose_spec (path h n).2.child).2

theorem chain (h : Rich master 0 goal) (l : n≤m) :
    Prefix (path h n).val (path h m).val n := by
  induction l with
  | refl => intro j _;rfl
  | @step m le ih => exact ih.trans ((adjacent h m).trim le)

noncomputable def limit (h : Rich master 0 goal) : Row :=
  fun i => (path h (i-20).toNat).val i

theorem reaches (h : Rich master 0 goal) (n : Nat) : Prefix (limit h) (path h n).val n :=
  fun i l => chain h (by omega : (i-20).toNat≤n) i (by omega)

theorem richness (h : Rich master 0 goal) (n : Nat) : Rich (limit h) n goal := by
  intro m
  obtain ⟨y,k,l,f,p⟩ := (path h n).2 m
  exact ⟨_,_,l,f,(reaches h n).trans p⟩

end Rule30.Quick.Stop.Free.Port.Span
