import Rule30.PentaTollSwiftLine
import Rule30.PentaTollSwiftPermit

/-! At the open dates only, request the OR of a finite preload and
a fixed return line. No test depends on the value at a closed date. -/
namespace Rule30.Penta.Toll.Swift.Nine.Code
set_option Elab.async false
variable {α : Type} (c : Code α)

def LineTests (w : List α) (u v : Nat → Bool) :=
  ∀j,c.permit j=true → (u j=true ↔ c.Seed w j ∨ ∃k,v k=true ∧ j=c.route 1 k)

variable {c} {w : List α} {u v : Nat → Bool}

theorem LineTests.route (p : c.LineTests w u v)
    (active : ∀k,v k=true → c.listen u (k/3)=true) : c.Line w (c.listen u) v := by
  constructor
  intro j
  rw [listen,Bool.and_eq_true]
  constructor
  · exact fun h => (p _ h.1).mp h.2
  intro h
  have a : c.permit j=true := by
    obtain ⟨i,l,rfl⟩|⟨k,e,rfl⟩ := h
    · exact c.allowsRoot _ _
    have r := active _ e
    rw [listen,Bool.and_eq_true] at r
    exact (c.admits 1 k _ (c.tritBound _)).mpr (.inr ⟨c.marked r.1,rfl⟩)
  exact ⟨a,(p _ a).mpr h⟩

/-- Once the preload ends, an empty interval yields a nine times
longer empty interval. This argument works even with no roots. -/
theorem Line.gaps (p : c.Line w u v) (active : ∀k,v k=true → u (k/3)=true)
    (t d : Nat) : ∃j,t≤j ∧ (∀i,i<d → u (j+i)=false) ∧ (∀i,i<3*d → v (3*j+i)=false) := by
  let n := c.period*w.length
  have gap (k : Nat) : ∃j,2*n+k≤j ∧ ∀i,i<9^k → u (j+i)=false := by
    induction k with
    | zero =>
      refine ⟨2*n,Nat.le_refl _,?_⟩
      intro i l
      have z := c.pos
      apply Bool.eq_false_iff.mpr
      intro h
      have a := (p.initial active _ (by unfold n;omega)).mp h
      have b := a.bounds
      unfold n at b
      omega
    | succ k ih =>
      obtain ⟨j,h,f⟩ := ih
      have l := c.pos
      refine ⟨c.period+9*j,by omega,?_⟩
      intro i b
      rw [Nat.pow_succ] at b
      apply Bool.eq_false_iff.mpr
      intro e
      obtain g|⟨m,a,r⟩ := (p.receive _).mp e
      · have w := g.bounds
        unfold n at h
        omega
      have z := c.tritBound (m/3)
      have q := active _ a
      unfold route at r
      rw [show m/3=j+i/9 by omega,f _ (by omega)] at q
      contradiction
  obtain ⟨j,h,f⟩ := gap (t+d)
  have b : d<9^(t+d) := by
    have := Nat.lt_two_pow_self (n:=t+d)
    have := Nat.pow_le_pow_left (show 2≤9 by decide) (t+d)
    omega
  refine ⟨j,by omega,fun i l => f i (by omega),?_⟩
  intro i l
  apply Bool.eq_false_iff.mpr
  intro e
  have z := active _ e
  rw [show (3*j+i)/3=j+i/3 by omega,f _ (by omega)] at z
  contradiction

end Rule30.Penta.Toll.Swift.Nine.Code
