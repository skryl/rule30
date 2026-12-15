import Rule30.CompassBellDuetWrite

/-!
The auxiliary cursor makes one initial pass through the original
tape. It never repeats the pass. Thereafter each input and each
appendant uses the same fixed state transitions on both cursors.
The table and the payload are parameters of this receiver.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Duet
open Plan (Target)
open Pulse (Word)
open HeadPilot (q)
open CTS (next initial halted Config)

variable {p : Target} {z j n : Nat} {x y : Row} {d f : Drive p} {a : Slot p}
  {c : Config p.prog}

inductive Lead (z : Nat) : Slot p → Row → Row → Slot p → Prop
  | stop {a x y} : emptyBit a.odd x=true → prepare z x y → Lead z a x y a
  | pop {a b x u y h} : emptyBit a.odd x=false → Pop x h u →
      Lead z a.next u y b → Lead z a x y b

def Setup (z : Nat) (x : Row) (d : Drive p) :=
  d.main=q.after x 1 ∧ Lead z (slot p 0) d.main d.aux d.tail

theorem lead (p : Target) (z j : Nat) (w : Word) (x : Row) (a : Slot p) :
    Lead z (slot p j) (delayed p z j w) x a ↔
      x=signal z (j+w.length) ∧ a=slot p (j+w.length) := by
  induction w generalizing j with
  | nil =>
    constructor
    · intro h
      cases h with
      | stop _ u => exact ⟨(prepared ..).mp u,rfl⟩
      | pop e _ _ => simp [slot,empty] at e
    rintro ⟨rfl,rfl⟩
    exact .stop (empty ..) ((prepared ..).mpr rfl)
  | cons b w ih =>
    rw [List.length_cons,show j+(w.length+1)=j+1+w.length by omega]
    constructor
    · intro h
      cases h with
      | stop e _ => simp [slot,empty] at e
      | pop _ g r =>
        obtain ⟨_,rfl⟩ := (pop ..).mp g
        rw [nextSlot] at r
        exact (ih _).mp r
    intro e
    refine .pop (empty ..) ((pop ..).mpr ⟨rfl,rfl⟩) ?_
    rw [nextSlot]
    exact (ih _).mpr e

theorem setup (p : Target) (z : Nat) (w : Word) (d : Drive p) :
    Setup z ((code p z).row w) d ↔ d=desk p z 0 w := by
  cases d with
  | mk x y a =>
    simp only [Setup,init,desk,Drive.mk.injEq]
    constructor
    · rintro ⟨rfl,g⟩
      exact ⟨rfl,(lead ..).mp g⟩
    rintro ⟨rfl,h⟩
    exact ⟨rfl,(lead ..).mpr h⟩

def Track (z : Nat) (c : Config p.prog) (a : Slot p) (d : Drive p) :=
  ∃ j, c.phase=phase p j ∧ a=slot p j ∧ d=desk p z j c.tape

theorem firstTrack (p : Target) (z : Nat) (w : Word) :
    Track z (initial p.prog w) (slot p 0) (desk p z 0 w) :=
  ⟨0,Fin.ext (by simp [initial,phase]),rfl,rfl⟩

theorem Track.marked (h : Track z c a d) :
    sample a.odd d.main=true ↔ p.marked c := by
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
inductive PulseAt (z : Nat) : Nat → Slot p → Drive p → Prop
  | now {a d} : sample a.odd d.main=true → PulseAt z 0 a d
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

end Rule30.Rotor.Front.Pair.Compass.Bell.Duet
