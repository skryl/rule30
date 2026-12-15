import Rule30.CompassBellCrestTempoFieldCarryEchoTrial

/-! Both lag tests and the four-window report are preserved through a
common fixed-exterior horizon, including edited histories. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Echo
open Pulse (Word)
open Recur
open Choral


open Peal (deck atTurn radius reaches)
open Rule30.HiddenTile
open Lilt (hears pulse)

def Aligned (r s : Nat → Row) (t : Nat) := ∀i≤t,hears r i ↔ hears s i
def orbit (w : Word) (d : Nat) := run (Choral.fixed w d)
def test (w : Word) (d n : Nat) (e f : Bool) :=
  Tap.trace (Choral.fixed w d) (atTurn n) e f

variable {r s : Nat → Row} {w : Word} {n k d t i : Nat} {e f : Bool}

theorem Aligned.edge (h : Aligned r s t) (l : i≤t) (n : Nat) :
    Echo.edge r n i ↔ Echo.edge s n i := by
  rw [Echo.edge,Echo.edge,h _ l,h _ (by omega : i-period*n≤t)]

theorem Aligned.report (h : Aligned r s t) (l : i≤t) : Echo.report r i ↔ Echo.report s i := by
  rw [Echo.report,Echo.report,h.edge (by omega : i-period≤t),h.edge (by omega : i-2*period≤t),
    h _ (by omega : i-period≤t),h _ l]

theorem retained (w : Word) (d : Nat) : Aligned (orbit w d) (run (programRow w)) (reaches w d) := by
  intro i l
  apply Lilt.congruent
  intro j a
  exact Choral.oak w d _ (by unfold reaches radius period at *;omega)

theorem sameTest (w : Word) (d n : Nat) (e f : Bool) (l : atTurn n≤(deck w).length+d) :
    Aligned (test w d n e f) (trial w n e f) (reaches w d) := by
  have g : Lilt.agree (Choral.fixed w d) (programRow w) (-↑(radius (deck w) d)) := by
    intro i a
    rw [Choral.fixed,Choral.join,if_neg (by omega)]
    rfl
  intro i a
  apply Lilt.congruent
  intro j b
  apply g.trace _ _ _ _ (by unfold radius period;omega)
  unfold reaches radius period at a
  unfold Oak.station radius period
  omega

theorem reports (w : Word) (d : Nat) (l : t≤reaches w d) :
    report (orbit w d) t ↔
      ∃k,t=pulse k ∧ Peal.marked w (Chime.date (deck w) k+1) :=
  ((retained w d).report l).trans (source w t)

theorem repeats (w : Word) (d : Nat) (l : t≤reaches w d) :
    Lilt.missed (orbit w d) t ↔ ∃n,w[n]?=some true ∧ packet n t :=
  ((retained w d).edge l 3).trans (stream w t)

theorem range (l : k≤(deck w).length+d) : pulse k≤reaches w d := by
  unfold pulse reaches radius period
  omega

theorem singleTest (w : Word) (d n t : Nat) (e f : Bool)
    (l : atTurn n≤(deck w).length+d) (g : t≤reaches w d) :
    (¬(Lilt.missed (test w d n e f) t ↔ Lilt.missed (orbit w d) t)) ↔
      packet n t ∧ e≠f := by
  have p : Lilt.missed (test w d n e f) t ↔ Lilt.missed (trial w n e f) t :=
    (sameTest w d n e f l).edge g 3
  have q : Lilt.missed (orbit w d) t ↔ Lilt.missed (run (programRow w)) t :=
    (retained w d).edge g 3
  rw [p,q,exclusive]

theorem stillChanges (w : Word) (d n k : Nat) (e f : Bool)
    (l : atTurn n<k) (g : k≤(deck w).length+d) :
    (¬(report (test w d n e f) (pulse k) ↔ report (orbit w d) (pulse k))) ↔
      channel w k=true ∧ e≠f := by
  rw [(sameTest w d n e f (by omega)).report (range g),(retained w d).report (range g),
    laterReport w n k e f l]

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Echo
