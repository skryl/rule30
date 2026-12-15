import Rule30.HiddenTileIvyBudDark

/-! The protected interval grows with the overshoot. It stays
longer than half a period. This excludes every smaller period
and all shifted copies of the active word between reports. -/
namespace Rule30.HiddenTile.Ivy.Bud
open Willow (Slot)

def protectedTime (n : Nat) := 153000+162*(n+2)

variable {x : Row} {i : Slot} {r : Nat → Row} {n t u p q : Nat}

theorem minus (a : Cyclic r 0 p) (b : Cyclic r 0 q) (e : q≤p) : Cyclic r 0 (p-q) := by
  intro k _
  rw [←b (k+(p-q)) (by omega),show k+(p-q)+q=k+p by omega,a _ (by omega)]

theorem remainder (a : Cyclic r 0 p) (b : Cyclic r 0 q) : Cyclic r 0 (p%q) := by
  have h := Nat.div_add_mod p q
  rw [Nat.mul_comm] at h
  rw [show p%q=p-p/q*q by omega]
  exact minus a (b.many _) (by omega)

theorem Ready.pulse (g : Ready x n i) (l : u≤protectedTime n) :
    run x (gate+u) 0=wave i u := by
  have h := (show Running (machine x) n i from g).travel
  rw [←trace,h.exit]
  obtain ⟨_,z,a,e⟩ := h.fly.launch.free
  have v := Ruler.same e u (-14-↑u) (by unfold rail reach;unfold protectedTime at l;omega)
  rw [Ruler.frame,Ruler.frame,Int.sub_add_cancel] at v
  rw [v]
  rcases Nat.lt_or_ge u 179 with w|w
  · exact a.scan w
  exact a.passed w

theorem Ready.large (g : Ready x n i) (a : Cyclic (run x) 0 p) (l : 0<p) :
    length n<2*p := by
  apply Classical.byContradiction
  intro e
  obtain ⟨v,h,w,c⟩ : ∃v,164<5+v ∧ 5+v+101≤protectedTime n ∧ Cyclic (run x) 0 v := by
    unfold length at e
    by_cases z : p≤159
    · exact ⟨160*p,by omega,by unfold protectedTime;omega,a.many 160⟩
    exact ⟨p,by omega,by unfold protectedTime;omega,a⟩
  have z : run x (gate+5) 0≠run x (gate+106) 0 := by
    rw [g.pulse (by unfold protectedTime;omega),g.pulse (by unfold protectedTime;omega)]
    exact (jumpAt i 5).mpr (by simp [pulseAt])
  rw [←c (gate+5) (by omega),←c (gate+106) (by omega),Nat.add_assoc,
    show gate+106+v=gate+(5+v+101) by omega,g.pulse (by omega),g.pulse w,
    jumpAt] at z
  unfold pulseAt at z
  omega

theorem Ready.primitive (g : Ready x n (recovered true)) (a : Cyclic (run x) 0 p) :
    length n ∣ p := by
  apply Nat.dvd_of_mod_eq_zero
  have v := remainder a g.cyclic
  have e := Nat.mod_lt p (length.pos n)
  by_cases z : p%length n=0
  · exact z
  have j := g.large v (by omega)
  have k := g.large (minus g.cyclic v (by omega)) (by omega)
  omega

theorem Ready.exactPhase (g : Ready x n (recovered true)) (e : activeWord (run x) n t) :
    length n ∣ t := by
  apply g.primitive
  intro q _
  have a := g.cyclic.many (q/length n)
  have b := Nat.mod_lt q (length.pos n)
  have v : q%length n+q/length n*length n=q := by
    rw [Nat.mul_comm,Nat.add_comm,Nat.div_add_mod]
  have h := e (q%length n) (by omega)
  rw [←(g.active 0) _ (by omega),Nat.mul_zero,Nat.zero_add] at h
  have c := a (q%length n) (by omega)
  rw [v] at c
  have z := a (t+q%length n) (by omega)
  rw [Nat.add_assoc,v,h] at z
  rw [Nat.add_comm,z,c]

end Rule30.HiddenTile.Ivy.Bud
