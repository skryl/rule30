import Rule30.BobbinLogicReturnPumpPath

/-! A large periodic prefix can be pumped with a bound depending
only on the grammar. Its required length grows linearly with the
arbitrary suffix. The suffix is kept byte-for-byte. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Pump
set_option Elab.async false

def threshold (q n : Nat) := power q + n*(colors q*power q)

variable {q : Nat} {g : Grammar q} {u : Node q}

private theorem monotone (q : Nat) {n m : Nat} (l : n≤m) :
    threshold q n≤threshold q m :=
  Nat.add_le_add_left (Nat.mul_le_mul_right _ l) _

/-- Follow the child crossing the boundary. If the suffix shrinks,
induct on its length. Otherwise the discarded sibling lies entirely
in the repeating part, so its size is uniformly bounded. -/
theorem tightBound (h : Tight g (capacity q) u) : u.span≤threshold q u.tail.length := by
  suffices ∀n, u.tail.length≤n → u.span≤threshold q n from this _ (Nat.le_refl _)
  intro n
  induction n generalizing u with
  | zero =>
    intro p
    have a := pureBound h (List.length_eq_zero_iff.mp (by omega))
    simpa only [threshold,Nat.zero_mul,Nat.add_zero] using a
  | succ n ih =>
    intro p
    apply Nat.le_of_not_gt
    intro l
    have g₀ : threshold q (n+1)=threshold q n+colors q*power q := by
      rw [threshold,threshold,Nat.succ_mul,Nat.add_assoc]
    let base := u.span-colors q*power q
    have l₀ : threshold q n<base := by unfold base;omega
    have big : 1<base := by
      have a : 0<power q := Nat.pow_pos (by decide)
      unfold threshold at l₀
      omega
    let P (i : Nat) (x : Node q) :=
      Tight g (capacity q) x ∧ x.tail=u.tail ∧ base+i*power q≤x.span ∧ x.span≤u.span
    have start : P (colors q) u := ⟨h,rfl,by unfold base;omega,Nat.le_refl _⟩
    refine shortPath (g:=g) (B:=capacity q) P base ?_ ?_ start
    · rintro i x ⟨a,_,e,f⟩
      exact ⟨a,by omega,by unfold capacity base;omega⟩
    rintro i x ⟨a,e,f,z⟩
    rw [Nat.succ_mul] at f
    rcases a.down (by omega) with ⟨v,_,c,k,r⟩|⟨v,w,_,hv,r,hw,j,_,s,b,t⟩
    · have small := ih c (by rw [e] at r;omega)
      omega
    have small := pureBound hv b
    exact ⟨w,⟨hw,t.trans e,by omega,by omega⟩,r,t.symm,by omega⟩

theorem pump (h : Covers g u 0) (l : threshold q u.tail.length<u.span) :
    Pumps g (capacity q) u := by
  apply Classical.byContradiction
  intro a
  exact Nat.not_lt_of_ge (tightBound ⟨h,a⟩) l

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Pump
