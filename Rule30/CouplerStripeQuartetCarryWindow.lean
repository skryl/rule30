import Rule30.CouplerStripeQuartetCarryLeast

/-! Nonconstant agreement on two periodic traces forces both a
split from equal old targets and a merge from opposite old targets
within every period. -/
namespace Rule30.WriteChain.Quartet
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

abbrev Stream := Nat → Bool

def Varies (f g : Stream) : Prop :=
  ∀u (v : Bool),¬∀i,u≤i → (f i ^^ g i)=v

def Change (f g : Stream) (i : Nat) (v : Bool) :=
  (f i ^^ g i)=v ∧ (f (i+1) ^^ g (i+1))=(!v)

def Responds (f g : Stream) (s L : Nat) :=
  ∀u,s≤u → ∀v : Bool,∃i,u≤i ∧ i<u+L ∧ Change f g i v

variable {f g : Stream} {s L : Nat}

theorem Varies.hit (h : Varies f g) (a : Cycle f s L) (b : Cycle g s L)
    (p : 0<L) (u : Nat) (l : s≤u) (v : Bool) :
    ∃i,u≤i ∧ i<u+L ∧ (f i ^^ g i)=v := by
  apply Classical.byContradiction
  intro bad
  apply h u (!v)
  intro i r
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases t : i<u+L
    · exact (show ∀a b : Bool,a≠b → a=(!b) by decide) _ _ (fun e => bad ⟨i,r,t,e⟩)
    have q := ih (i-L) (by omega) (by omega)
    rw [show i=i-L+L by omega,a _ (by omega),b _ (by omega)]
    exact q

theorem crosses {i j : Nat} {v : Bool} (c : i≤j)
    (z : (f i ^^ g i)=v) (q : (f j ^^ g j)=(!v)) :
    ∃t,i≤t ∧ t<j ∧ Change f g t v := by
  apply Classical.byContradiction
  intro bad
  have same (k : Nat) (y : i+k≤j) : (f (i+k) ^^ g (i+k))=v := by
    induction k with
    | zero => exact z
    | succ k ih =>
      have t := ih (by omega)
      rw [←Nat.add_assoc]
      exact (show ∀a b : Bool,a≠(!b) → a=b by decide) _ _ (fun e =>
        bad ⟨i+k,by omega,by omega,t,e⟩)
  have k := same (j-i) (by omega)
  rw [Nat.add_sub_of_le c,q] at k
  exact (show ∀a : Bool,(!a)≠a by decide) _ k

theorem Varies.responds (h : Varies f g) (a : Cycle f s L) (b : Cycle g s L)
    (p : 0<L) : Responds f g s L := by
  intro u l v
  obtain ⟨i,w,r,z⟩ := h.hit a b p u l v
  obtain ⟨j,c,d,q⟩ := h.hit a b p i (by omega) (!v)
  obtain ⟨t,m,n,e⟩ := crosses c z q
  by_cases y : t<u+L
  · exact ⟨t,by omega,y,e⟩
  refine ⟨t-L,by omega,by omega,?_⟩
  unfold Change at e
  rw [show t=t-L+L by omega,show t-L+L+1=t-L+1+L by omega,
    a _ (by omega),b _ (by omega),a _ (by omega),b _ (by omega)] at e
  exact e

end Rule30.WriteChain.Quartet
