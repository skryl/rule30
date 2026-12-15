import Rule30.QuickStopApertureCount
import Rule30.Cascade

/-! Bounded observation of the unmodified orbit. Safe means only that
the physical five-tick alarm at site 3 has not occurred. -/
namespace Rule30.Quick.Stop.Free.Port.Aperture

def Safe (x : Row) (n : Nat) := Armed x ∧ ∀ t<11*n, ¬reports x t
def panel (x : Row) (k : Nat) : Fin 7 → Nat := fun i => seen x (k+i.val)
def Interior (x : Row) (k : Nat) := 80≤k ∧ Safe x (k+86)

variable {x : Row} {k n r : Nat}

theorem Safe.quiet (h : Safe x n) (l : r<11*n) : Quiet x r := by
  intro j
  induction j using Nat.strongRecOn with
  | ind j ih =>
    intro a
    cases b : trial x j with
    | false => rfl
    | true =>
      have f : First (trial x) j := ⟨b,fun i d => ih i d (by omega)⟩
      exact False.elim (h.2 (11*j+10) (by omega) ((h.1.word f).mpr rfl))

theorem Interior.index (h : Interior x k) :
    ∃ i,i<111 ∧ ∃ s,Language x k 6 s ∧ get 7 i=trace s 7 := by
  obtain ⟨s,u⟩ := allows h.2.1
    (h.2.quiet (r:=11*(k+6)+878) (by omega)) h.1 (n:=6) (by omega)
  obtain ⟨i,l,v⟩ := u.bounded (m:=7) (by decide)
  exact ⟨i,l,s,u,v⟩

/-- Even 112 independently chosen armed rows and starting times must
repeat one entire seven-command view of sites 1 through 23. -/
theorem collision (rows : Nat → Row) (times : Nat → Nat)
    (h : ∀ j,Interior (rows j) (times j)) :
    ∃ i j,i<j ∧ j≤111 ∧ panel (rows i) (times i)=panel (rows j) (times j) := by
  let f (j : Nat) := Classical.choose (h j).index
  have r (j : Nat) := Classical.choose_spec (h j).index
  obtain ⟨i,j,l,v,e⟩ := Cascade.duplicate 111 f (fun j => (r j).1)
  obtain ⟨s,a,t⟩ := (r i).2
  obtain ⟨z,b,u⟩ := (r j).2
  have p := t.symm.trans ((congrArg (get 7) e).trans u)
  exact ⟨i,j,l,v,funext (fun m => same a b (by decide) p m m.isLt)⟩

/-- Arbitrary postprocessing of a fixed seven-snapshot view cannot
recover every seven-bit word from these silent intervals. -/
theorem missing (read : (Fin 7 → Nat) → Nat) :
    ¬ ∀ i<128,∃ x k,Interior x k ∧ read (panel x k)=i := by
  intro all
  have p (i : Nat) : ∃ y : Row × Nat,
      Interior y.1 y.2 ∧ read (panel y.1 y.2)=i%128 := by
    obtain ⟨z,j,w⟩ := all (i%128) (by omega)
    exact ⟨(z,j),w⟩
  let y (i : Nat) := Classical.choose (p i)
  have u (i : Nat) := Classical.choose_spec (p i)
  obtain ⟨i,j,l,v,e⟩ := collision (fun i => (y i).1) (fun i => (y i).2) (fun i => (u i).1)
  have t := (u i).2.symm.trans ((congrArg read e).trans (u j).2)
  omega

private theorem high : ∀ a b : Fin 12, (after a.val).testBit b.val=true →
    ((key (simple a.val)).testBit 22 || (key (simple b.val)).testBit 22)=true := by
  decide +kernel

theorem site (x : Row) (j : Nat) : (seen x j).testBit 22=run x (11*j) 23 := by
  rw [seen,show 8388608=2^23 by decide,←Agree.truncate _ _ _ (by decide),
    low_bit _ (by decide)]
  rfl

theorem consecutive (l : 80≤k) (h : Safe x (k+81)) :
    (run x (11*k) 23 || run x (11*(k+1)) 23)=true := by
  obtain ⟨s,m⟩ := allows h.1
    (h.quiet (r:=11*(k+1)+878) (by omega)) l (n:=1) (by omega)
  have v := high ⟨s 0,(m.1 0 (by decide)).1⟩ ⟨s 1,(m.1 1 (by decide)).1⟩
    (m.2 0 (by decide))
  dsimp only at v
  rw [←site,←site,(m.1 1 (by decide)).2]
  exact (show seen x k=key (simple (s 0)) from (m.1 0 (by decide)).2).symm ▸ v

end Rule30.Quick.Stop.Free.Port.Aperture
