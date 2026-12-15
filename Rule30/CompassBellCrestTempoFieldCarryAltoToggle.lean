import Rule30.CompassBellCrestTempoFieldCarryAltoEdit

/-! Single edits flip the selected waits forever. Double edits restore all wait and mark observations. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Alto
open Pulse (Word)
open Recur
open Rule30.HiddenTile
open Routing.Op (LeftEq Pins)
open Fir (view)
open Lilt (pulse)


variable {w : Word} {k i : Nat}

theorem response (l : k<Coda.last w 1) (e f : Bool) (j : Nat) :
    let r := system w
    let t := date w j
    Read (edited w k e f) t (Recur.flip (ask r t) e f) (follow r t (-8730)) := by
  obtain ⟨_,a,b,_⟩ := (regular w).read j
  change Read _ _ (Recur.flip (ask (run (code.row w)) _) e f) (follow (run (code.row w)) _ _)
  rw [date,a,b]
  have g (s : Bool) : Recur.flip (Trill.first (!s) (j%3)) e f =
      Trill.first (!(Recur.flip s e f)) (j%3) := by
    unfold Trill.first
    split <;> cases s <;> cases e <;> cases f <;> decide
  rw [g]
  exact (modified l e f).read j

theorem changes (l : k<Coda.last w 1) (e f : Bool) (j : Nat) :
    let x := edited w k e f
    let y := system w
    let t := date w j
    (delay (ask x t)≠delay (ask y t) ↔ e≠f) ∧
      (follow x t (-8722)≠follow y t (-8722) ↔ e≠f ∧ follow y t (-8730)=true) := by
  obtain ⟨_,a,_,b⟩ := response l e f j
  obtain ⟨_,p,q,r⟩ := paired w j
  rw [←p,←q] at r
  dsimp only
  rw [a,b,r]
  cases ask (system w) (date w j) <;> cases follow (system w) (date w j) (-8730) <;>
    cases e <;> cases f <;> decide

theorem toggled (l : k<Coda.last w 1) (e f : Bool) (t : Nat) :
    (¬(high (edited w k e f) t ↔ high (system w) t)) ↔
      e≠f ∧ ∃j,t=date w (3*j+1)+1 := by
  rw [system,(regular w).high,(modified l e f).high]
  unfold date
  cases Chime.root (Trill.seq w) <;> cases e <;> cases f <;> simp [Recur.flip]

theorem rescue (i : Nat) (a : k<i) (b : i≤Coda.last w 1) (e f : Bool) :
    Contacts (edited w k e f (period*i+8614)) (-8614)
      (Recur.flip (Chime.current (Trill.seq w) i) e f) (Chime.menu (Trill.seq w) i) := by
  rw [edited,launch,row,Chime.current,Trill.seq,Duet.menu]
  exact renewed _ _ _ a b

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Alto
