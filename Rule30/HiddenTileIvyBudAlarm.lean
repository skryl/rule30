import Rule30.HiddenTileIvyBudParity

/-! Two all-time tests at absolute site zero. A fixed temporal
word of length P works for the selected hardware. Its parity
alone also suffices. Neither test needs the launch phase. -/
namespace Rule30.HiddenTile.Ivy.Bud
open Willow (Slot)

variable {x y : Row} {n t : Nat} {i : Slot} {b : Bool}

theorem state.constant (b : Bool) (k : Nat) : state (recovered b) k=recovered b := by
  rw [state]
  split
  · rfl
  rw [next,product.recovered]

theorem Ready.cyclic (g : Ready x n (recovered b)) : Cyclic (run x) 0 (length n) := by
  intro u _
  have e := g.compare g (u/length n+1) (u/length n) (Nat.mod_lt u (length.pos n))
  rw [state.constant,state.constant,Nat.mul_succ,
    show length n*(u/length n)+length n+u%length n=u+length n by
      have h := Nat.div_add_mod u (length n);omega,Nat.div_add_mod] at e
  exact Decidable.byContradiction (fun h => (by simp [differs] : ¬differs (recovered b)
    (recovered b) (u%length n)) (e.mp h))

theorem Ready.reference (g : Ready x n (recovered false)) (u : Nat) :
    run x u 0=signal n u := by
  have a : Ready (seed n 0) n (recovered false) := seed.ready _ _
  have h := g.compare a (u/length n) (u/length n) (Nat.mod_lt u (length.pos n))
  rw [Nat.div_add_mod] at h
  exact Decidable.byContradiction (fun q => (by simp [differs] : ¬differs
    (state (recovered false) (u/length n)) (state (recovered false) (u/length n))
    (u%length n)) (h.mp q))

theorem Ready.ones (g : Ready x n (recovered true)) (t : Nat) :
    ¬matchParity (run x) n t := by
  rw [matchParity,count.periodic g.cyclic]
  apply (parity.breakpoints (u:=length n) _).mpr
  · unfold odd length;omega
  intro u l
  have h := g.compare (seed.ready n 0) 0 0 l
  rw [Nat.mul_zero] at h
  rw [h]
  change differs 3 0 u ↔ _
  rw [Count.Peak.exposed]
  rfl

theorem Ready.none (g : Ready x n (recovered true)) (t : Nat) :
    ¬alarm (run x) n t := fun a => g.ones t a.parity

theorem Ready.soon (g : Ready x n i) (h : product i=false) :
    alarm (run x) n (length n) := by
  have z := Running.returned g 0
  rw [next,h,orbit,Nat.mul_one,machine,Fir.view_run] at z
  have a : Ready (run x (length n)) n (recovered false) := Aligned.start z
  intro u _
  rw [run_add,a.reference]

theorem Ready.exact (g : Ready x n i) :
    ((∃t,alarm (run x) n t) ↔ product i=false) ∧
    ((∃t,matchParity (run x) n t) ↔ product i=false) := by
  have h : (∃t,matchParity (run x) n t) → product i=false := by
    rintro ⟨u,a⟩
    by_cases z : product i=false
    · exact z
    have e : i=recovered true := (by decide : ∀j : Slot,¬product j=false → j=recovered true) i z
    rw [e] at g
    exact False.elim (g.ones _ a)
  exact ⟨⟨fun ⟨u,a⟩ => h ⟨u,a.parity⟩,fun z => ⟨_,g.soon z⟩⟩,
    ⟨h,fun z => ⟨_,(g.soon z).parity⟩⟩⟩

end Rule30.HiddenTile.Ivy.Bud
