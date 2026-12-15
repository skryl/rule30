import Rule30.CompassBellSyncWrite

/-!
All three heads observe a single synchronized row. A finite table
and payload determine the slot control. The positions of the depth
head and timer supply unbounded external storage. The alarm samples
an ordinary cell only at the instants selected by the receiver.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Sync
open Plan (Target)
open Pulse (Word)
open CTS (next initial halted Config)
open Duet (Slot slot nextSlot)

variable {p : Target} {z j n : Nat} {d f : Desk p} {a : Slot p}
  {c : Config p.prog}

def Track (z : Nat) (c : Config p.prog) (a : Slot p) (d : Desk p) :=
  ∃ j, c.phase=phase p j ∧ a=slot p j ∧ d=desk p z j c.tape

theorem firstTrack (p : Target) (z : Nat) (w : Word) :
    Track z (initial p.prog w) (slot p 0) (desk p z 0 w) :=
  ⟨0,Fin.ext (by simp [initial,phase]),rfl,rfl⟩

theorem Track.marked (h : Track z c a d) :
    sample z a.odd d.tail.odd d.row=true ↔ p.marked c := by
  obtain ⟨j,e,rfl,rfl⟩ := h
  rw [Target.marked,e]
  exact mark ..

theorem Track.advance (h : Track z c a d) (g : Follow z a d f) :
    Track z (next c) a.next f := by
  obtain ⟨j,e,rfl,rfl⟩ := h
  cases c with
  | mk i w =>
    dsimp only at e g
    subst i
    cases w with
    | nil => exact False.elim (stationary p z j f g)
    | cons b w =>
      rw [nextSlot,(follow ..).mp g]
      refine ⟨j+1,Fin.ext (rotation p j),rfl,?_⟩
      cases b <;> simp [next,emit]

theorem Track.step (h : Track z c a d) (l : ¬halted c) : ∃ f, Follow z a d f := by
  obtain ⟨j,_,rfl,rfl⟩ := h
  cases e : c.tape with
  | nil => exact False.elim (l e)
  | cons b w => exact ⟨_,(follow ..).mpr rfl⟩

/-- The index numbers the sample for the proof. The cursor program
simply repeats the transition until the physical NOR is high or the
source is empty. -/
inductive PulseAt (z : Nat) : Nat → Slot p → Desk p → Prop
  | now {a d} : sample z a.odd d.tail.odd d.row=true → PulseAt z 0 a d
  | later {a d f n} : Follow z a d f → PulseAt z n a.next f → PulseAt z (n+1) a d

theorem Track.pulse (h : Track z c a d) (n : Nat) :
    PulseAt z n a d ↔ p.marked (iterateSource next c n) := by
  induction n generalizing c a d with
  | zero =>
    constructor
    · intro v;cases v with | now g => exact h.marked.mp g
    exact fun g => .now (h.marked.mpr g)
  | succ n ih =>
    rw [iterateSource]
    constructor
    · intro v
      cases v with
      | later g w => exact (ih (h.advance g)).mp w
    intro g
    by_cases l : halted c
    · rw [show next c=c by rw [next,l]] at g
      have r : iterateSource next c n=c := by
        clear ih g
        induction n with
        | zero => rfl
        | succ n e => rw [iterateSource,show next c=c by rw [next,l],e]
      rw [r] at g
      have u := g.2
      rw [show c.tape=[] from l] at u
      contradiction
    obtain ⟨f,w⟩ := h.step l
    exact .later w ((ih (h.advance w)).mpr g)

def alarm (p : Target) (z : Nat) (x : Row) :=
  ∃ d, Setup z x d ∧ ∃ n, PulseAt z n (slot p 0) d

theorem atInstruction (p : Target) (z : Nat) (w : Word) (n : Nat) :
    (∃ d, Setup z ((code p z).row w) d ∧ PulseAt z n (slot p 0) d) ↔
      p.marked (iterateSource next (initial p.prog w) n) := by
  simp only [setup,exists_eq_left]
  exact (firstTrack p z w).pulse n

theorem correct (p : Target) (z : Nat) (w : Word) :
    alarm p z ((code p z).row w) ↔ Halts next p.marked (initial p.prog w) := by
  simp only [alarm,setup,exists_eq_left,Halts]
  exact exists_congr (firstTrack p z w).pulse

theorem compact (p : Target) (w : Word) :
    alarm p 0 ((code p 0).row w) ↔ Halts next p.marked (initial p.prog w) :=
  correct p 0 w

theorem packed (p : Target) (w : Word) :
    alarm p (program p) (input p w) ↔ Halts next p.marked (initial p.prog w) :=
  correct p (program p) w

end Rule30.Rotor.Front.Pair.Compass.Bell.Sync
