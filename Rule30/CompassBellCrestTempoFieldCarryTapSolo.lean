import Rule30.CompassBellCrestTempoFieldCarryTapSwap

/-! Compare a silent stream with its single-one variant.
Either raw edit interchanges their entire alarm histories. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Tap
open Pulse (Word)
open Recur
open Choral


open Peal (atTurn Start deck)

def solo (n : Nat) : Word := List.replicate n false ++ [true]
def test (n : Nat) := Choral.programRow (solo n)
def reports (r : Nat → Row) (t : Nat) := ∃u,Recur.signal r u ∧ t=u+period+31290
def firstReport (r : Nat → Row) (t : Nat) := reports r t ∧ ∀i<t,¬reports r i

variable {m v : Menu} {w : Word} {e f : Bool} {n k i t : Nat}

theorem entry (n : Nat) : Start (solo n) n := by
  constructor
  · rw [solo,List.getElem?_append_right (by simp),List.length_replicate,Nat.sub_self]
    rfl
  intro j l
  rw [solo,List.getElem?_append_left (by simpa using l)]
  simp [List.getElem?_replicate,l]

theorem unique (h : (solo n)[i]?=some true) : i=n := by
  have l : i<(solo n).length := Nat.lt_of_not_ge fun g => by
    rw [List.getElem?_eq_none g] at h
    contradiction
  have p := (entry n).2 i
  simp [solo] at l
  exact Nat.le_antisymm (by omega) (Nat.le_of_not_lt fun v => p v h)

theorem edits (n : Nat) (h : e≠f) :
    Changes (Chime.menu []) (Chime.menu (deck (solo n))) (atTurn n) e f := by
  constructor
  · rw [Peal.ticked,Chime.tick,show atTurn n%3=2 by unfold atTurn;omega,(entry n).high.2]
    cases e <;> cases f <;> first | contradiction | rfl
  intro i l
  apply Classical.byContradiction
  intro g
  obtain ⟨j,u,p⟩ := Peal.locate (Ne.symm g)
  exact l (u.trans (congrArg atTurn (unique p)))

theorem unchanged (m : Menu) (k : Nat) (e : Bool) : Changes m m k e e :=
  ⟨by cases m k <;> cases e <;> rfl,fun _ _ => rfl⟩

theorem Changes.report (h : Changes m v k e f) (t : Nat) :
    reports (trace (Choral.initial m false) k e f) t ↔
      Recur.Tag.reports (Choral.initial v false) t := by
  simp only [reports,Recur.Tag.reports,h.response.pair,(Choral.independent v false).pair]

theorem Changes.first (h : Changes m v k e f) (t : Nat) :
    firstReport (trace (Choral.initial m false) k e f) t ↔
      Peal.report (Choral.initial v false) t := by
  simp only [firstReport,Peal.report,h.report]

theorem activated (n : Nat) (h : e≠f) :
    firstReport (trace Choral.quiet (atTurn n) e f) (Peal.alert n) :=
  ((edits n h).first _).mpr (Choral.firstReport (entry n))

theorem suppressed (n : Nat) (h : e≠f) (t : Nat) :
    ¬reports (trace (test n) (atTurn n) e f) t :=
  fun p => Choral.silent _ (((edits n h).reverse.report _).mp p)

theorem double (k : Nat) (e : Bool) (t : Nat) :
    ¬reports (trace Choral.quiet k e e) t :=
  fun p => Choral.silent _ (((unchanged (Chime.menu []) k e).report _).mp p)

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Tap
