import Rule30.CompassPerchCode

/-!
Actual Queue visits from the installed patch. A new visit is
admitted only by the calibrated physical move relation. This
includes the whole previous pop, append and return.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Perch

open Pulse (Word)
open Ruler (frame)
open CTS (Program initial Config)
open Queue (launch panel)

def current (p : Program) (w : Word) := Siren.after (CTS.initial p w)
def view (p : Program) (w : Word) := (panel p).after ((code p).row w)
def move (p : Program) (w : Word) (t a : Nat) :=
  (board p w).Move p.size (Queue.data p).length (view p w t) a

inductive Visit (p : Program) (w : Word) : Nat → Nat → Prop
  | start : Visit p w 0 0
  | more {i t a : Nat} : Visit p w i t → move p w t a → Visit p w (i+1) (t+a)

variable {p : Program} {w : Word} {i t : Nat}

theorem linked (h : Visit p w i t) :
    let j := index p w i
    let c := current p w i
    c.phase=Queue.phase p j ∧ view p w t=(board p w).deck j c.tape ∧
    launch (index p w 0) w+t=launch j c.tape := by
  induction h with
  | start =>
    dsimp only
    refine ⟨?_,?_,rfl⟩
    · apply Fin.ext
      rw [phase]
      rfl
    rw [view,Queue.Panel.origin,encoded]
    rfl
  | @more i t a h u ih =>
    let s := board p w
    let j := index p w i
    let c := current p w i
    have step : current p w (i+1)=CTS.next c := by rw [current,Siren.add];rfl
    have grow : index p w (i+1)=j+3 := by unfold j index;omega
    dsimp only
    rw [step,grow,view,Queue.Panel.plus]
    change _ ∧ (panel p).after (view p w t) a=_ ∧ _
    obtain ⟨e,f,g⟩ := ih
    have z : s.State c (view p w t) := ⟨j,e,f⟩
    have l : c.tape≠[] := (s.transition (enabled p w) z).1.mp ⟨a,u⟩
    change c.phase=Queue.phase p j at e
    change view p w t=s.deck j c.tape at f
    change launch _ w+t=launch j c.tape at g
    change s.Move p.size _ (view p w t) a at u
    obtain ⟨k,v⟩ := c
    dsimp only at l e f g ⊢
    subst k
    cases v with
    | nil => contradiction
    | cons b v =>
      rw [f] at u ⊢
      rw [(s.move (enabled p w) ..).mp u]
      refine ⟨Fin.ext (Queue.rotation ..),?_,?_⟩
      · change s.q.after _ _=s.deck _ _
        rw [s.result]
        cases b <;> simp [Queue.production,CTS.next]
      rw [←Nat.add_assoc,g,(Queue.crossed ..).2]
      cases b <;> simp [Queue.production,CTS.next]

theorem state (h : Visit p w i t) :
    (board p w).State (current p w i) (view p w t) :=
  ⟨_,(linked h).1,(linked h).2.1⟩

theorem arrives (p : Program) (w : Word) (i : Nat) (h : (current p w i).tape≠[]) :
    ∃ t, Visit p w i t := by
  induction i with
  | zero => exact ⟨0,.start⟩
  | succ i ih =>
    have f : (current p w i).tape≠[] := by
      intro e
      unfold current at e
      rw [current,Siren.add,Siren.freeze e] at h
      exact h e
    obtain ⟨t,u⟩ := ih f
    obtain ⟨a,z⟩ := ((board p w).transition (enabled p w) (state u)).1.mpr f
    exact ⟨_,.more u z⟩

theorem unique (a : Visit p w i t) {u : Nat} (b : Visit p w i u) : t=u :=
  Nat.add_left_cancel ((linked a).2.2.trans (linked b).2.2.symm)

theorem positive (a : Visit p w i t) : i≤t := by
  induction a with
  | start => exact Nat.le_refl _
  | more h u ih =>
    have v := ((board p w).transition (enabled p w) (state h)).2 _ u
    omega

end Rule30.Rotor.Front.Pair.Compass.Perch
