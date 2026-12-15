import Rule30.CompassBellCrestTempoFieldCarryEchoTrace

/-! All possible menus share one eleven-bit occurrence history except for
one data bit per turn. Even windows crossing turn boundaries are covered. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Echo
open Pulse (Word)
open Recur
open Choral


open Rule30.HiddenTile
open Lilt (hears)

def hear (r : Nat → Row) (start : Nat) := hears r (start+10)

structure Pattern (r : Nat → Row) (b : Menu) : Prop where
  data : ∀k,hears r (Lilt.pulse k) ↔ b k=false
  fixed : ∀k t,t<period → t≠9218 → (hear r (period*k+t) ↔ hear Lilt.background t)

variable {m v : Menu} {i j k t : Nat} {r : Nat → Row} {x y : Row}

theorem same (h : Choral.Loaded m i x) (g : Choral.Loaded v j y)
    (l : t<period) (d : t≠9218) : hear (run x) t ↔ hear (run y) t := by
  by_cases p : 7820≤t ∧ t<8604
  · exact iff_of_false (excludes h p.1 p.2) (excludes g p.1 p.2)
  by_cases q : 9218<t ∧ t≤9232
  · exact iff_of_false (beyond h q.1 q.2) (beyond g q.1 q.2)
  apply Lilt.congruent
  intro j u
  exact stable h g (by omega) (by unfold hazard Recur.gap;omega)

theorem moved (x : Row) (k t : Nat) :
    hear (run x) (period*k+t) ↔ hear (run (Recur.gate x k)) t := by
  simp only [hear,hears,Nat.add_sub_cancel,Recur.gate,←run_add,←Nat.add_assoc]

theorem ordinary (h : Choral.Loaded m 0 x) : Pattern (run x) (emits m (x 0)) := by
  refine ⟨Lilt.pulseAt h.signals,?_⟩
  intro k t l d
  rw [moved]
  exact same (h.live k).1 (Choral.loaded []).1 l d

theorem installed (m : Menu) (s : Bool) : Pattern (run (Choral.initial m s)) (emits m s) := by
  have g := ordinary (Choral.activated m s).1
  rwa [(Choral.activated _ _).2] at g

def change (m : Menu) (k : Nat) (e f : Bool) : Menu :=
  fun i => if i=k then Recur.flip (m k) e f else m i

theorem changes (m : Menu) (k : Nat) (e f : Bool) :
    Tap.Changes m (change m k e f) k e f :=
  ⟨(if_pos rfl).symm,fun _ l => (if_neg l).symm⟩

theorem unchanged (h : Choral.Loaded m 0 x) (k : Nat) (e f : Bool) (l : t<Recur.anchor k+10) :
    Tap.trace x k e f t Oak.station=run x t Oak.station := by
  by_cases g : t<period*k+8614
  · rw [Tap.earlier _ _ g]
  by_cases p : t<Recur.anchor k
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt g)
    exact Lilt.stable h h k e f (by unfold Recur.anchor at p;omega)
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt p)
  have a : j<44 := by omega
  have r := Tap.diagnostic h k e f k j (by omega)
  have s := h.signals k j (by omega)
  rw [Lilt.wave _ ⟨j,a⟩] at r s
  exact r.trans s.symm

theorem edited (m : Menu) (k : Nat) (e f : Bool) :
    Pattern (Tap.trace (Choral.initial m false) k e f) (emits (change m k e f) false) := by
  have q := changes m k e f
  refine ⟨Lilt.pulseAt q.response,?_⟩
  intro i t l d
  by_cases u : period*i+t<Recur.anchor k
  · rw [←(installed m false).fixed i t l d]
    apply Lilt.congruent
    intro j a
    exact unchanged (Choral.activated m false).1 k e f (by omega)
  rw [←(installed (change m k e f) false).fixed i t l d]
  apply Lilt.congruent
  intro j a
  exact Lilt.future q (by omega)

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Echo
