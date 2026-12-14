import Rule30.TransitOrientation

/-!
Under transitivity every prefix admits an odd return. Otherwise the
parity of a visit time gives a locally visible alternating label.
-/
namespace Rule30.Transit.Cuts

private def atTime (x : X) (n r : Nat) : Domain :=
  fun y => ∃ t, Near n x (steps y (2*t+r))

private theorem atTime_open (x : X) (n r : Nat) : IsOpen (atTime x n r) := by
  rintro y ⟨t,q⟩
  exact ⟨n+2*(2*t+r),fun z h => ⟨t,Near.trans q (Near.steps h)⟩⟩

theorem odd_return (tr : Transitive) : OddReturn := by
  classical
  intro n x
  apply Classical.byContradiction
  intro never
  let A := atTime x n 0
  let B := atTime x n 1
  let D : Domain := fun y => A y ∨ B y
  have oa : IsOpen A := atTime_open _ _ _
  have ob : IsOpen B := atTime_open _ _ _
  have disjoint (y : X) (a : A y) (b : B y) : False := by
    obtain ⟨t,p⟩ := a
    obtain ⟨r,q⟩ := b
    by_cases le : t ≤ r
    · apply never
      refine ⟨steps y (2*t+0),r-t,p,?_⟩
      rwa [← steps_add, show 2*t+0+(2*(r-t)+1) = 2*r+1 by omega]
    · apply never
      refine ⟨steps y (2*r+1),t-r-1,q,?_⟩
      rwa [← steps_add, show 2*r+1+(2*(t-r-1)+1) = 2*t+0 by omega]
  have ab (y : X) (a : A y) : B (next y) := by
    obtain ⟨t,h⟩ := a
    obtain ⟨p,hp,r⟩ := periodic y
    have ret : steps y (p+p) = y := by rw [steps_add,r,r]
    refine ⟨p+t-1,?_⟩
    rw [steps_next,show 2*(p+t-1)+1+1=(p+p)+(2*t+0) by omega,steps_add,ret]
    exact h
  have ba (y : X) (b : B y) : A (next y) := by
    obtain ⟨t,h⟩ := b
    exact ⟨t,by rwa [steps_next]⟩
  have s : Invariant D := fun y d => Or.elim d (fun u => .inr (ab y u)) (fun u => .inl (ba y u))
  have o : IsOpen D := by
    intro y d
    rcases d with a|b
    · obtain ⟨k,p⟩ := oa y a
      exact ⟨k,fun z h => Or.inl (p z h)⟩
    · obtain ⟨k,p⟩ := ob y b
      exact ⟨k,fun z h => Or.inr (p z h)⟩
  have den := o.dense tr s (y:=x) (Or.inl ⟨0,Near.refl _ _⟩)
  apply noAlternation tr
  refine ⟨D,fun y => decide (A y),den,s,?_,?_⟩
  · intro y d
    rcases d with a|b
    · obtain ⟨k,p⟩ := oa y a
      exact ⟨k,fun z q => ⟨Or.inl (p _ q),by simp [a,p z q]⟩⟩
    · obtain ⟨k,p⟩ := ob y b
      have u (z : X) (h : B z) : ¬ A z := fun g => disjoint z g h
      exact ⟨k,fun z q => ⟨Or.inr (p _ q),by simp [u y b,u z (p z q)]⟩⟩
  · intro y d
    rcases d with a|b
    · have u : ¬ A (next y) := fun i => disjoint _ i (ab y a)
      simp [a,u]
    · have v : ¬ A y := fun i => disjoint _ i b
      simp [ba y b,v]

end Rule30.Transit.Cuts
