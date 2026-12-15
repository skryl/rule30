import Rule30.QuickStopFreeSpanFinite

/-! Recover a compatible past from unboundedly many unrelated finite first breaks. -/
namespace Rule30.Quick.Stop.Free.Port.Span

variable {x y z : Row} {n m t i j k : Nat}

/-- The candidate lies k misses before a fast success and has an
arbitrarily long quiet past, up to any finite spatial precision. -/
def Past (k : Nat) (z : Row) (m : Nat) :=
  ∃y,Fast y (m+k) ∧ z=run y (11*m)

def Deep (x : Row) (k : Nat) := ∀n,Rich x n (Past k)

theorem Past.fast (h : Past k x m) : Fast x k := by
  obtain ⟨y,p,rfl⟩ := h
  simpa only [Nat.add_sub_cancel] using p.advance (Nat.le_add_left k m)

theorem Deep.fast (h : Deep x k) : Fast x k := by
  obtain ⟨z,_,_,v,p⟩ := h (radius k) 0
  have b := v.fast
  exact b.retain (p.symm.prime b.1) p.symm (Nat.le_refl _)

theorem deep_iff : Unlimited ↔ ∃x,Deep x 0 := by
  constructor
  · intro u
    have a : Rich master 0 (Past 0) := by
      intro m
      obtain ⟨y,g⟩ := u m
      have v : Past 0 (run y (11*m)) m := ⟨y,g,rfl⟩
      exact ⟨_,_,Nat.le_refl _,v,common last.1 v.fast.1⟩
    exact ⟨_,richness a⟩
  rintro ⟨_,h⟩ n
  obtain ⟨_,_,l,⟨y,f,_⟩,_⟩ := h 0 n
  exact ⟨_,f.advance (by omega)⟩


def Before (x : Row) (k : Nat) (z : Row) (m : Nat) :=
  ∃j,m≤j ∧ Past (k+1) z j ∧ Prefix x (run z 11) m

theorem Deep.pick (h : Deep x k) : Rich master 0 (Before x k) := by
  intro m
  obtain ⟨z,j,l,⟨y,f,rfl⟩,p⟩ := h m (m+1)
  cases j with
  | zero => omega
  | succ j =>
    have w : Past (k+1) (run y (11*j)) j :=
      ⟨_,by rwa [show j+(k+1)=j+1+k by omega],rfl⟩
    rw [Nat.mul_succ,run_add] at p
    exact ⟨_,_,Nat.le_refl _,⟨_,by omega,w,p⟩,common last.1 w.fast.1⟩

theorem Deep.back (h : Deep x k) : ∃z,Deep z (k+1) ∧ run z 11=x := by
  refine ⟨limit h.pick,?_,?_⟩
  · intro n m
    obtain ⟨z,i,l,⟨j,d,b,_⟩,p⟩ := richness h.pick n m
    exact ⟨_,_,Nat.le_trans l d,b,p⟩
  funext i
  let n := (i-20).toNat
  obtain ⟨z,j,l,⟨_,_,_,a⟩,p⟩ := richness h.pick (n+11) n
  exact ((p.evolve (Nat.le_refl _)).trans (a.symm.trim l)) i (by unfold n;omega)

end Rule30.Quick.Stop.Free.Port.Span
