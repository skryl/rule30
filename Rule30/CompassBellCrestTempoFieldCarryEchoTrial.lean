import Rule30.CompassBellCrestTempoFieldCarryEchoLive

/-! A tap change on any data pair toggles only its three lag-three events.
The same edit changes every later marked report having a fresh high. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Echo
open Pulse (Word)
open Recur
open Choral


open Peal (atTurn)
open Lilt (pulse)

def trial (w : Word) (n : Nat) (e f : Bool) := Tap.trace (programRow w) (atTurn n) e f
def revised (w : Word) (n : Nat) (e f : Bool) := change (channel w) (atTurn n) e f

variable {n i t k : Nat} {m : Menu} {r : Nat → Row} {w : Word} {e f : Bool}

theorem updated (w : Word) (n : Nat) (e f : Bool) :
    Pattern (trial w n e f) (emits (revised w n e f) false) := edited _ _ _ _

theorem remains (w : Word) (n : Nat) (e f : Bool) : Coded (revised w n e f) := by
  constructor
  · rw [revised,change,if_neg (by unfold atTurn;omega)]
    exact (coded w).1
  intro j
  rw [revised,change,if_neg (by unfold atTurn;omega),change,if_neg (by unfold atTurn;omega)]
  exact (coded w).2 j

theorem single (g : packet n t) (h : Pattern r (emits m false)) (u : Coded m) :
    Lilt.missed r t ↔ m (atTurn n)=true := by
  obtain ⟨k,p,rfl⟩ := g
  exact content h u p

theorem exclusive (w : Word) (n t : Nat) (e f : Bool) :
    (¬(Lilt.missed (trial w n e f) t ↔ Lilt.missed (run (programRow w)) t)) ↔
      packet n t ∧ e≠f := by
  by_cases p : packet n t
  · rw [single p (updated _ _ _ _) (remains _ _ _ _),single p (live _) (coded _),
      revised,change,if_pos rfl,and_iff_right p]
    cases channel w (atTurn n) <;> cases e <;> cases f <;> decide
  have g : Lilt.missed (trial w n e f) t ↔ Lilt.missed (run (programRow w)) t := by
    rw [all (updated _ _ _ _) (remains _ _ _ _),all (live _) (coded _)]
    apply exists_congr
    intro i
    by_cases q : i=n
    · subst i;simp [p]
    rw [revised,change,if_neg (by unfold atTurn;omega)]
  simp [p,g]

theorem readReport (h : Pattern r (emits m false)) (u : Coded m) (k : Nat) :
    report r (pulse k) ↔ joint m k := by
  rw [exact h u]
  constructor
  · rintro ⟨j,l,g⟩
    rwa [show k=j by unfold pulse period at l;omega]
  exact fun g => ⟨k,rfl,g⟩

theorem laterReport (w : Word) (n k : Nat) (e f : Bool) (l : atTurn n<k) :
    (¬(report (trial w n e f) (pulse k) ↔ report (run (programRow w)) (pulse k))) ↔
      channel w k=true ∧ e≠f := by
  have q := changes (channel w) (atTurn n) e f
  rw [readReport (updated _ _ _ _) (remains _ _ _ _),readReport (live _) (coded _),
    joint,joint,revised,←q.after false l,←q.elsewhere k (by omega)]
  cases Recur.state (channel w) false k <;> cases channel w k <;>
    cases e <;> cases f <;> decide

theorem contacts (w : Word) (n k : Nat) (e f : Bool) (l : atTurn n<k) :
    Contacts (trial w n e f (period*k+8614)) (-8614)
      (Recur.state (revised w n e f) false k) (channel w k) := by
  have q := changes (channel w) (atTurn n) e f
  rw [revised,←q.after false l]
  have p := Tap.renewed (Choral.loaded (Peal.deck w)).1 e f l
  rw [(Choral.loaded _).2] at p
  exact p

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Echo
