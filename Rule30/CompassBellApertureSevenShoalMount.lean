import Rule30.CompassBellApertureSevenShoalSentry

/-!
Arbitrary Queue programs can share the orbit, including the growing
eastward data. The moving event decoder has access to the command.
No correspondence with the stationary alarm is asserted for this
whole class.
-/
namespace Rule30.Watched.Control.Seven.Edge.Shoal.Mounted
open Rotor.Front.Pair.Compass
open Pulse (Word)
open CTS (Program)
open Tag (Bits)

def word (p : Program) (w : Word) (k n u : Nat) :=
  Queue.Tower.Sentry.pack (Queue.Tower.Sentry.input p w k n u)

def budget (x : Nat) := (extent [] x).log2+1

def tape (p : Program) (w : Word) (k n u : Nat) :=
  input (budget (word p w k n u)) [] (word p w k n u)

def Event {p : Program} {w : Word} (m : Queue.Tower.Mount p w) (v : Bits)
    (h : Nat → Nat) (i t : Nat) :=
  let c := Siren.after (CTS.initial p w) i
  let T := (Queue.panel p).P*t
  ∃ j,c.phase=Queue.phase p j ∧
    ∀ a,readAt v (h T) (m.d+a+↑T)=m.panelOf.deck j c.tape a

theorem event {p : Program} {w : Word} (m : Queue.Tower.Mount p w)
    {v : Bits} {h r : Nat → Nat} (q : Path v m.x h r) {i t : Nat} (e : m.Visit i t) :
    Event m v h i t := by
  obtain ⟨j,g,f⟩ := m.event e
  exact ⟨j,g,fun a => by rw [q.exact];exact f a⟩

theorem every (p : Program) (w : Word) (k n u : Nat) :
    let m := Queue.Tower.Sentry.mount p w k n u
    let v := tape p w k n u
    ∃ h r,Path v m.x h r ∧
      (∀ i,(Siren.after (CTS.initial p w) i).tape≠[] →
        ∃ t,m.Visit i t ∧ Event m v h i t) ∧
      (reaches v ↔ Halts advance finished ([],word p w k n u)) := by
  let m := Queue.Tower.Sentry.mount p w k n u
  let v := tape p w k n u
  have a : Legal (budget (word p w k n u)) [] (word p w k n u) :=
    ⟨rfl,Nat.le_of_lt Nat.lt_log2_self⟩
  obtain ⟨h,r,g⟩ := a.path
  change Path v m.x h r at g
  refine ⟨h,r,g,?_,a.correct⟩
  intro i l
  obtain ⟨t,b⟩ := m.existsAt i l
  exact ⟨t,b,event m g b⟩

end Rule30.Watched.Control.Seven.Edge.Shoal.Mounted
