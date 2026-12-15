import Rule30.HiddenTileIvyUnary
import Rule30.HiddenTileIvyThree

/-! Three sparse readings of a single column detect a transition to the
empty slot. The gap is fixed by the instruction table. The test never
reads the phase, the table entries, the program state or an address. -/
namespace Rule30.HiddenTile.Ivy
open Twig (Feed state Strike)
open Willow (Slot)

def falling (r : Nat → Row) (p t : Nat) :=
  r t 0=true ∧ r (t+2) 0=false ∧ r (t+period*p) 0=false

variable {x : Row} {f : Feed} {i : Slot} {k p u : Nat}

def Pulses (r : Nat → Row) (b : Nat → Slot) :=
  ∀k u,u≤horizon → r (period*k+gate+u) 0=wave (b k) u

variable {r : Nat → Row} {b : Nat → Slot}

private theorem witnessAt (g : Pulses r b) (q : Compares r p b)
    (l : u<period) (h : falling r p (period*k+u)) : u=24616 := by
  have v := (q k u l).mp (by rw [h.2.2,h.1];decide)
  rcases v with ⟨a|b,_⟩|⟨c,_⟩
  · subst u
    have w := h.2.1
    rw [show period*k+24483+2=period*k+gate+33 by unfold gate;omega,
        g _ _ (by decide)] at w
    exact False.elim (Bool.false_ne_true (w.symm.trans
      ((by decide +kernel : ∀a : Slot,wave a 33=true) _)))
  · subst u
    have w := h.2.1
    rw [show period*k+24517+2=period*k+gate+67 by unfold gate;omega,
        g _ _ (by decide)] at w
    exact False.elim (Bool.false_ne_true (w.symm.trans
      ((by decide +kernel : ∀a : Slot,wave a 67=true) _)))
  exact c

theorem Pulses.atTurn (g : Pulses r b) (q : Compares r p b) (k : Nat)
    (l : u<period) :
    falling r p (period*k+u) ↔
      u=24616 ∧ b k≠0 ∧ b (k+p)=0 := by
  by_cases e : u=24616
  · subst u
    rw [falling,show period*k+24616+period*p=period*(k+p)+gate+164 by
        rw [Nat.mul_add];unfold gate;omega,
      show period*k+24616+2=period*k+gate+166 by unfold gate;omega,
      show period*k+24616=period*k+gate+164 by unfold gate;omega,
      g _ _ (by decide),g _ _ (by decide),g _ _ (by decide)]
    exact (by decide +kernel : ∀a b : Slot,(wave a 164=true ∧ wave a 166=false ∧ wave b 164=false) ↔
        24616=24616 ∧ a≠0 ∧ b=0) _ _
  exact iff_of_false (fun h => e (witnessAt g q l h)) (fun h => e h.1)

theorem Pulses.all (g : Pulses r b) (q : Compares r p b) (t : Nat) :
    falling r p t ↔ ∃k,t=period*k+24616 ∧ b k≠0 ∧ b (k+p)=0 := by
  constructor
  · intro h
    have v := g.atTurn q (t/period) (Nat.mod_lt t (by decide))
    rw [Nat.div_add_mod] at v
    exact ⟨_,by have := (v.mp h).1;unfold period at *;omega,(v.mp h).2⟩
  rintro ⟨k,rfl,c,d⟩
  exact (g.atTurn q k (by decide)).mpr ⟨rfl,c,d⟩

theorem Ready.falling (g : Ready x f i) (q : Repeats f 0 p) (t : Nat) :
    Ivy.falling (run x) p t ↔
      ∃k,t=period*k+24616 ∧ state f 0 i k≠0 ∧ state f 0 i (k+p)=0 :=
  Pulses.all g.waveAt (g.compareClock q) t

theorem Ready.editedFalling {d j : Nat} (g : Ready x f i) (q : Repeats f 0 p)
    (a : occupied x k) (v : Strike d j) (t : Nat) :
    Ivy.falling (veto x k d j) p t ↔
      ∃u,t=period*u+24616 ∧ updated f 0 i k u≠0 ∧ updated f 0 i k (u+p)=0 := by
  apply Pulses.all _ (g.changedCompare q a v)
  intro u w l
  rw [←editedTrace]
  exact Aligned.revised g (k:=k) a v u w l

def trip (r : Nat → Row) (p t : Nat) := falling r p t ∧ r (t+period) 0=false

theorem Pulses.emptyBit (g : Pulses r b) (k : Nat) :
    r (period*k+24616+period) 0=false ↔ b (k+1)=0 := by
  rw [show period*k+24616+period=period*(k+1)+gate+164 by unfold period gate;omega,
    g _ _ (by decide)]
  exact (by decide +kernel : ∀i : Slot,wave i 164=false ↔ i=0) _

theorem Pulses.tripAt (g : Pulses r b) (q : Compares r p b) (t : Nat) :
    trip r p t ↔ ∃k,t=period*k+24616 ∧ b k≠0 ∧ b (k+1)=0 ∧ b (k+p)=0 := by
  rw [trip,g.all q]
  constructor
  · rintro ⟨⟨k,rfl,c,d⟩,e⟩
    exact ⟨k,rfl,c,(g.emptyBit k).mp e,d⟩
  rintro ⟨k,rfl,c,d,e⟩
  exact ⟨⟨k,rfl,c,e⟩,(g.emptyBit k).mpr d⟩

theorem Pulses.single (g : Pulses r b) (q : Compares r p b)
    (a : 0<p) {n : Nat} (e : ∀k,b k=0 ↔ n≤k) (t : Nat) :
    trip r p t ↔ 0<n ∧ t=period*(n-1)+24616 := by
  rw [g.tripAt q]
  constructor
  · rintro ⟨k,rfl,c,d,_⟩
    rw [ne_eq,e] at c
    rw [e] at d
    exact ⟨by omega,by rw [show n-1=k by omega]⟩
  rintro ⟨z,rfl⟩
  exact ⟨_,rfl,fun v => by have := (e _).mp v;omega,(e _).mpr (by omega),(e _).mpr (by omega)⟩

end Rule30.HiddenTile.Ivy
