import Rule30.CompassBellCrestTempoFieldCarryTrillHandoff

/-! After the unique trigger, every launch and both physical readings are determined by the local cells. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Trill
open Pulse (Word)
open Recur
open Choral
open Lilt (pulse)
open Rule30.HiddenTile
open Two.Feedback.Five
open Fir (view)
open Ruler (frame)


def key (r : Nat → Row) (u t : Nat) := inspect r u t 0
def afterWait (r : Nat → Row) (u t i : Nat) :=
  let d := delay (key r u t)
  inspect r u (t+d) (-↑(i-d : Nat))

def Draw (r : Nat → Row) (u t : Nat) (a b : Bool) :=
  flag r u t ∧ key r u t=a ∧ afterWait r u t 4=b ∧ afterWait r u t 10=(a&&b)

variable {r : Nat → Row} {n t u i : Nat} {w : Word} {x : Row} {s e f : Bool}

theorem exact (h : Service r n x) (a : Oak.Last x s) (t : Nat) :
    flag r (restart n) t ↔ ∃j,t=stamp j := by
  let k := t/30
  have b : t=30*k+t%30 := by unfold k;omega
  rw [flag,translated h a,panel h a]
  change seen x (30*5600+t) ↔ _
  rw [←exactFlags a]
  rw [b,←Nat.add_assoc,←Nat.left_distrib,flags a _ (by omega),flags a _ (by omega)]

theorem detected (h : Service r n x) (a : Oak.Last x s) (k : Nat) (l : i<3) :
    Draw r (restart n) (30*k+slot i) (first s i) (second i) := by
  have g := (moving a (5600+k) l).live
  rw [Nat.left_distrib,Nat.add_assoc] at g
  unfold Draw flag afterWait key
  dsimp only
  rw [translated h a,panel h a,panel h a,←Nat.add_assoc (30*5600) (30*k+slot i)]
  exact g

theorem reads (h : Service r (Coda.last w 1) x) (a : Oak.Last x (Recur.flip (tail w) e f))
    (j : Nat) : Draw r (restart (Coda.last w 1)) (stamp j)
      (Recur.flip (Chime.current (seq w) (startTurn w+j)) e f)
      (Chime.menu (seq w) (startTurn w+j)) := by
  have l : j%3<3 := by omega
  rw [show startTurn w+j=startTurn w+3*(j/3)+j%3 by omega,menu _ _ l,values _ _ l]
  have p : Recur.flip (first (tail w) (j%3)) e f=first (Recur.flip (tail w) e f) (j%3) := by
    unfold first
    split
    · rfl
    cases tail w <;> cases e <;> cases f <;> decide
  rw [p]
  exact detected h a _ l

theorem ordinary (w : Word) :
    Service (run ((Coda.code 1).row w)) (Coda.last w 1) (exit w) := by
  intro t
  rw [exit,Fir.view_run,←run_add]

theorem trial {k : Nat} (l : k<Coda.last w 1) (e f : Bool) :
    Service (Tap.trace ((Coda.code 1).row w) k e f) (Coda.last w 1) (edited w k e f) := by
  intro t
  rw [edited,Fir.view_run,←Tap.same _ _ _ _ (by unfold Recur.anchor period;omega)]

theorem natural (w : Word) (j : Nat) :
    Draw (run ((Coda.code 1).row w)) (restart (Coda.last w 1)) (stamp j)
      (Chime.current (seq w) (startTurn w+j)) (Chime.menu (seq w) (startTurn w+j)) := by
  have p : Oak.Last (exit w) (Recur.flip (tail w) false false) := by
    simpa [Recur.flip] using starts w
  simpa [Recur.flip] using reads (ordinary w) p j

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Trill
