import Rule30.HiddenTileIvyRim

/-! Two discrepancies against a lag of 101 ticks. The later one
falls on the fixed end of the corridor. An apparent pair straddling
the unknown part of the trace would put one of the discrepancies
strictly inside the quiet interval of the following turn. -/
namespace Rule30.HiddenTile.Ivy
open Willow (Slot)
variable {s : Nat → Row} {b : Nat → Slot} {t u d : Nat}

def beats (s : Nat → Row) (d t : Nat) := edge s t ∧ edge s (t+(153069-d))

theorem Edges.quiet (g : Edges s b) (k : Nat) (a : 164<u) (l : u<153069) :
    ¬edge s (anchor k+u) := by
  rw [g k u (by omega)]
  unfold pulseAt
  omega

theorem Edges.locate (g : Edges s b) (q : d≤164) (h : beats s d t) :
    ∃k u,t=anchor k+u ∧ d≤u ∧ pulseAt (b k) u := by
  obtain ⟨a,c⟩ := h
  by_cases z : t<gate
  · let v := t+(153069-d)-gate
    rw [show t+(153069-d)=anchor 0+v by unfold anchor v gate;unfold gate at z;omega] at c
    exact False.elim (g.quiet _ (by unfold v gate;omega) (by unfold v;omega) c)
  let k := (t-gate)/period
  let u := (t-gate)%period
  have l : u<period := Nat.mod_lt _ (by decide)
  have e : t=anchor k+u := by
    unfold k u anchor
    have := Nat.div_add_mod (t-gate) period
    omega
  rw [e] at a c
  by_cases p : 153069≤u
  · let v := u+(153069-d)-period
    rw [show anchor k+u+(153069-d)=anchor (k+1)+v by unfold anchor v period;omega] at c
    exact False.elim (g.quiet _ (by unfold v period;omega) (by unfold v;omega) c)
  by_cases r : u<d
  · rw [Nat.add_assoc] at c
    exact False.elim (g.quiet _ (by omega) (by omega) c)
  exact ⟨_,_,e,by omega,((g k u (by omega)).mp a).resolve_right (by omega)⟩

theorem Edges.matchAt (g : Edges s b) (k d : Nat) (l : d≤164) :
    beats s d (anchor k+d) ↔ pulseAt (b k) d := by
  rw [beats,g k _ (by omega),or_iff_left (show d≠153069 by omega),
    Nat.add_assoc,Nat.add_sub_of_le (show d≤153069 by omega),g _ _ (Nat.le_refl _)]
  simp

theorem Edges.empty (g : Edges s b) (t : Nat) :
    beats s 164 t ↔ ∃k,t=anchor k+164 ∧ b k=0 := by
  constructor
  · intro h
    obtain ⟨k,u,e,l,p⟩ := g.locate (by decide) h
    unfold pulseAt at p
    have a : u=164 := by omega
    subst u
    exact ⟨k,e,by simpa using p⟩
  rintro ⟨k,rfl,h⟩
  rw [g.matchAt _ _ (by decide),pulseAt]
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨Or.inr rfl,h⟩))))))

end Rule30.HiddenTile.Ivy
