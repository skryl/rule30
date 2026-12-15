import Rule30.CompassBellCrestTempoFieldCarryEchoPattern

/-! Unphased comparisons at any whole number of turns.
Lag one recovers a fresh operand from the two-contact result. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Echo
open Pulse (Word)
open Recur
open Choral


open Lilt (hears pulse)

def edge (r : Nat → Row) (n t : Nat) :=
  period*n+10≤t ∧ ¬(hears r t ↔ hears r (t-period*n))

variable {m b : Menu} {n k t : Nat} {r : Nat → Row} {a : Bool}

theorem Pattern.slots (h : Pattern r b) (g : edge r n t) :
    ∃k,n≤k ∧ t=pulse k := by
  let k := (t-10)/period
  let i := (t-10)%period
  have l : n≤k ∧ i<period ∧ t=period*k+i+10 ∧ t-period*n=period*(k-n)+i+10 := by
    have u := g.1
    unfold i k period at *
    omega
  by_cases d : i=9218
  · exact ⟨k,l.1,by unfold pulse;omega⟩
  exfalso
  apply g.2
  have p := (h.fixed k i l.2.1 d).trans (h.fixed (k-n) i l.2.1 d).symm
  unfold hear at p
  rwa [←l.2.2.1,←l.2.2.2] at p

theorem Pattern.changed (h : Pattern r b) (l : n≤k) :
    edge r n (pulse k) ↔ b k≠b (k-n) := by
  rw [edge,show pulse k-period*n=pulse (k-n) by unfold pulse period;omega,h.data,h.data]
  have p : period*n+10≤pulse k := by unfold pulse period;omega
  rw [and_iff_right p]
  cases b k <;> cases b (k-n) <;> decide

theorem Pattern.events (h : Pattern r b) (n t : Nat) :
    edge r n t ↔ ∃k,n≤k ∧ t=pulse k ∧ b k≠b (k-n) := by
  constructor
  · intro g
    obtain ⟨k,l,rfl⟩ := h.slots g
    exact ⟨k,l,rfl,(h.changed l).mp g⟩
  rintro ⟨k,l,rfl,d⟩
  exact (h.changed l).mpr d

theorem fresh (h : Pattern r (emits m a)) (l : 1≤k) :
    edge r 1 (pulse k) ↔ m k=false := by
  rw [h.changed l,emits,emits,Nat.sub_add_cancel l,Recur.state]
  cases Recur.state m a k <;> cases m k <;> decide

theorem inputs (h : Pattern r (emits m a)) (t : Nat) :
    edge r 1 t ↔ ∃k,1≤k ∧ t=pulse k ∧ m k=false := by
  constructor
  · intro g
    obtain ⟨k,l,rfl⟩ := h.slots g
    exact ⟨k,l,rfl,(fresh h l).mp g⟩
  rintro ⟨k,l,rfl,d⟩
  exact (fresh h l).mpr d

theorem third (r : Nat → Row) (t : Nat) : Lilt.missed r t ↔ edge r 3 t := by
  rfl

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Echo
