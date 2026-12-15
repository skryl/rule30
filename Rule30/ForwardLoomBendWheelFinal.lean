import Rule30.ForwardLoomBendWheelProgram

/-! A six-sample test at site zero. A break at the end of the next
corridor would mean the computation continues. Its absence singles
out just the last full turn, even after earlier visits to state 00. -/
namespace Rule30.ForwardLoom.Bend.Wheel.Stop
open HiddenTile
open HiddenTile.Willow (Slot)
open HiddenTile.Twig (Feed state)
open HiddenTile.Ivy (edge beats gate pulseAt)

def alarm (r : Nat → Row) (t : Nat) :=
  beats r 164 t ∧ ¬edge r (t+359655)

variable {x : Row} {f : Feed} {n m k u t : Nat} {i : Slot}

theorem Script.release (g : Script x f n m i) (u : Nat) :
    edge (run x) (anchor m+u) ↔ pulseAt (state f n i m) u := by
  rw [edge,anchor,Nat.add_assoc (period*m),Nat.add_assoc (period*m),
    Nat.add_assoc gate,run_add x (period*m),run_add x (period*m)]
  exact (show run (atTurn x m) (gate+u) 0≠run (atTurn x m) (gate+(u+101)) 0 ↔ _
    by rw [g.endAt.wave,g.endAt.wave,Ivy.jumpAt])

theorem Script.active (g : Script x f n m i) (s : k<m) (l : u≤153069) :
    edge (run x) (anchor k+u) ↔ pulseAt (state f n i k) u ∨ u=153069 := by
  have h := (g.during k s).home
  rw [edge,anchor,Nat.add_assoc (period*k),Nat.add_assoc (period*k),
    Nat.add_assoc gate,run_add x (period*k),run_add x (period*k)]
  rw [←atTurn,←Ivy.trace,←Ivy.trace]
  by_cases a : u≤152899
  · rw [or_iff_left (show u≠153069 by omega)]
    exact (show _ ↔ _ by
      rw [show run (Ivy.machine (atTurn x k)) (gate+u) Ivy.probe=Ivy.wave (state f n i k) u by
          exact h.sensed u (by unfold Ivy.horizon;omega),
        show run (Ivy.machine (atTurn x k)) (gate+(u+101)) Ivy.probe=
          Ivy.wave (state f n i k) (u+101) by
          exact h.sensed _ (by unfold Ivy.horizon;omega),Ivy.jumpAt])
  by_cases z : u=153069
  · subst u
    exact iff_of_true h.round.last (Or.inr rfl)
  exact iff_of_false (fun e => e (h.round.still (by omega) (by omega)))
    (by unfold pulseAt;omega)

theorem Script.quiet (g : Script x f n m i) (s : k≤m) (a : 164<u) (l : u<153069) :
    ¬edge (run x) (anchor k+u) := by
  rcases Nat.lt_or_eq_of_le s with b|rfl
  · rw [g.active b (by omega)]; unfold pulseAt;omega
  rw [g.release];unfold pulseAt;omega

theorem Script.locate (g : Script x f n m i) (h : beats (run x) 164 t) :
    ∃k,k<m ∧ t=anchor k+164 ∧ state f n i k=0 := by
  obtain ⟨a,c⟩ := h
  by_cases b : anchor m≤t
  · let v := t+(153069-164)-anchor m
    rw [show t+(153069-164)=anchor m+v by unfold v;omega,g.release] at c
    unfold pulseAt v at c;omega
  by_cases l : t<gate
  · let v := t+(153069-164)-gate
    rw [show t+(153069-164)=anchor 0+v by unfold anchor v gate;unfold gate at l;omega] at c
    exact False.elim (g.quiet (by omega) (by unfold v gate;omega) (by unfold v;omega) c)
  let k := (t-gate)/period
  let u := (t-gate)%period
  have p : u<period := Nat.mod_lt _ (by decide)
  have e : t=anchor k+u := by
    unfold k u anchor
    have := Nat.div_add_mod (t-gate) period
    omega
  have s : k<m := by unfold anchor period at b e;omega
  rw [e] at a c
  by_cases z : 153069≤u
  · let v := u+(153069-164)-period
    rw [show anchor k+u+(153069-164)=anchor (k+1)+v by unfold anchor v period;omega] at c
    exact False.elim (g.quiet (by omega) (by unfold v period;omega) (by unfold v;omega) c)
  by_cases r : u<164
  · rw [Nat.add_assoc] at c
    exact False.elim (g.quiet (by omega) (by omega) (by omega) c)
  rw [g.active s (by omega)] at a
  unfold pulseAt at a
  have w : u=164 := by omega
  exact ⟨k,s,by omega,by simpa [w] using a⟩

theorem Script.check (g : Script x f n m i) (s : k<m) :
    alarm (run x) (anchor k+164) ↔ state f n i k=0 ∧ k+1=m := by
  have h : anchor k+164+359655=anchor (k+1)+153069 := by unfold anchor period;omega
  rw [alarm,beats,h,show anchor k+164+(153069-164)=anchor k+153069 by omega,
    g.active s (by decide),g.active s (by decide)]
  by_cases a : k+1=m
  · rw [a,g.release]
    simp [pulseAt]
  rw [g.active (show k+1<m by omega) (by decide)]
  simp [a]

theorem Script.report (g : Script x f n (m+1) i) (t : Nat) :
    alarm (run x) t ↔ t=period*m+24616 ∧ state f n i m=0 := by
  have e : anchor m+164=period*m+24616 := by unfold anchor gate;omega
  constructor
  · intro h
    obtain ⟨k,s,u,p⟩ := g.locate h.1
    rw [u,g.check s] at h
    rw [show k=m by omega] at u p
    exact ⟨u.trans e,p⟩
  rintro ⟨rfl,l⟩
  rw [←e,g.check (by omega)]
  exact ⟨l,rfl⟩

end Rule30.ForwardLoom.Bend.Wheel.Stop
