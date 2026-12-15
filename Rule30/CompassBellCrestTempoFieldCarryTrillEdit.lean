import Rule30.CompassBellCrestTempoFieldCarryTrillSource

/-! Changing an actual stationary tap switches every subsequent moving selector and wait. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Trill
open Pulse (Word)
open Recur
open Choral
open Lilt (pulse)
open Rule30.HiddenTile
open Two.Feedback.Five
open Fir (view)
open Ruler (frame)


def edited (w : Word) (k : Nat) (e f : Bool) :=
  view (Tap.trace ((Coda.code 1).row w) k e f (Recur.anchor (Coda.last w 1))) (-8697)

variable {w : Word} {m : Menu} {k n : Nat}

theorem arrives (m : Menu) (e f : Bool) (l : k<n) :
    Oak.Last (view (Tap.trace (Coda.start m n) k e f (Recur.anchor n)) (-8697))
      (Recur.flip (emits m false n) e f) := by
  obtain ⟨a,b⟩ := Coda.restored m e f l (Nat.le_refl n)
  rw [Nat.sub_self,Coda.build] at a
  have g := Choral.emitted a
  rw [b,flipResult,Recur.out,←Tap.same _ _ _ _ (by unfold period;omega)] at g
  exact g

theorem retained (l : k<Coda.last w 1) (e f : Bool) :
    Oak.Last (edited w k e f) (Recur.flip (tail w) e f) := by
  rw [edited,Coda.launch,tail,Chime.current,seq,Duet.menu]
  exact arrives _ _ _ l

theorem response (l : k<Coda.last w 1) (e f : Bool) (j : Nat) :
    Read (edited w k e f) (stamp j)
      (Recur.flip (ask (exit w) (stamp j)) e f) (query (exit w) (stamp j) 4) := by
  obtain ⟨_,a,b,_⟩ := (paired w j).live
  rw [a,b]
  exact turn (retained l e f) j

theorem changes (l : k<Coda.last w 1) (e f : Bool) (j : Nat) :
    let x := edited w k e f
    let y := exit w
    let t := stamp j
    (waitFor x t≠waitFor y t ↔ e≠f) ∧
      (query x t 10≠query y t 10 ↔ e≠f ∧ query y t 4=true) := by
  obtain ⟨_,a,_,b⟩ := (response l e f j).live
  obtain ⟨_,p,q,r⟩ := (paired w j).live
  rw [←p,←q] at r
  dsimp only [waitFor]
  rw [a,b,r]
  cases ask (exit w) (stamp j) <;> cases query (exit w) (stamp j) 4 <;>
    cases e <;> cases f <;> decide

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Trill
