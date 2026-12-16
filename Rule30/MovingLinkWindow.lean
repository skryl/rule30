import Rule30.MovingLinkBudget

/-! Excluding a range of long-run repair speeds. No assumption on
the delay of any individual repair is needed. -/
namespace Rule30.MovingLink.Angle
variable {x : Row} {d : Int} {r : Nat} {s : Nat → Nat}

theorem short (h : Course.Steps x d r) : r≤106 := by
  apply Classical.byContradiction
  intro l
  have z := (h 71 (by omega)).damaged
  obtain ⟨i,b,e⟩ := upperWitness (j:=71) (by decide) z
  obtain ⟨u,v,w,q,g⟩ := budget (n:=4253) e (by decide)
  let k := u/53
  let c := u%53
  have a := ((h k (by unfold k;omega)).quiet.1 c (by unfold c;omega)).1
  rw [←run_add] at a
  rw [show u=53*k+c by unfold k c;omega] at w
  have y := lowerBound (j:=k) (by omega) a w
  unfold rank at q
  unfold k at y
  omega

/-- Find a nearby station with a substantially greater cumulative delay.
Its date can lie on either side of the starting date. -/
theorem gain (h : March x d s) (j n : Nat) (l : 305*n+696491≤533*s j) :
    ∃ k, 533*s k≤533*s j+172*n+280203 ∧
      41*s j+2173*(k+1)+n≤41*s (k+1)+2173*j+4252 := by
  obtain ⟨i,b,e⟩ := upperWitness (h.phase j) (h.damaged j)
  obtain ⟨u,v,w,q,g⟩ := budget e l
  obtain ⟨k,a,f⟩ := h.cover u
  have m := ((h.clean k).1 (u-s k) (by omega)).1
  rw [←run_add] at m
  have y := lowerBound (h.phase k) m (by rwa [Nat.add_sub_of_le a])
  unfold rank at q
  exact ⟨k,by omega,by omega⟩

/-- The mean time per link cannot stay between 51 and 56 ticks, even
allowing a fixed additive slack on the cumulative times. -/
theorem window (h : March x d s) (C : Nat)
    (l : ∀ j, 51*j≤s j+C) (u : ∀ j, s j≤56*j+C) : False := by
  let T := 20000+16*C
  let D := fun i => 56*i+C-s i
  have f (j : Nat) (a : T≤j) :
      ∃ m, 41*s j+2173*m+89*j≤41*s m+2173*j+4252 ∧ D m<D j := by
    have b := l j
    have c := u j
    obtain ⟨k,v,w⟩ := gain h j (89*j) (by unfold T at a; omega)
    have e := l k
    have g := u (k+1)
    exact ⟨k+1,w,by unfold T at a; unfold D;omega⟩
  have impossible (n j : Nat) (q : D j=n) (a : 53*j+3*T+C≤s j) : False := by
    induction n using Nat.strongRecOn generalizing j with
    | ind n ih =>
      have b := u j
      obtain ⟨m,c,e⟩ := f j (by omega)
      exact ih (D m) (by omega) m rfl (by unfold T at *;omega)
  obtain ⟨m,c,_⟩ := f (20*T) (by omega)
  have b := l (20*T)
  exact impossible (D m) m rfl (by unfold T at *; omega)

end Rule30.MovingLink.Angle
