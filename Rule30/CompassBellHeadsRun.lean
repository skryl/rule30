import Rule30.CompassBellHeadsWrite

/-!
For every fixed marked table and payload, start three heads at the
source ray of the same first strobe. Repeatedly sample the literal
gate and follow the three-head transition. The index n counts samples
in the statement of the theorem. No register holds it in the reader.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Heads
open HeadPilot (q)
open Plan (Target)
open Pulse (Word)
open CTS (next initial halted Config)
open Duet (Slot slot delayed sample)

variable {p : Target} {z j n : Nat} {x : Row} {a : Slot p} {d f : Station p}
    {c : Config p.prog}

def start (p : Target) (x : Row) : Station p := ⟨q.after x 1,none⟩

def Track (z : Nat) (c : Config p.prog) (a : Slot p) (d : Station p) :=
  ∃ j old, c.phase=phase p j ∧ a=slot p j ∧ d=station p z j c.tape old

theorem first (p : Target) (z : Nat) (w : Word) :
    Track z (initial p.prog w) (slot p 0) (start p ((code p z).row w)) := by
  rw [start,Duet.init]
  exact ⟨0,false,Fin.ext (by simp [initial,phase]),rfl,rfl⟩

theorem Track.marked (h : Track z c a d) :
    sample a.odd d.main=true ↔ p.marked c := by
  obtain ⟨j,_,e,rfl,rfl⟩ := h
  rw [Target.marked,e]
  exact Duet.mark ..

theorem Track.advance (h : Track z c a d) (g : Follow z a d f) :
    Track z (next c) a.next f := by
  obtain ⟨j,old,e,rfl,rfl⟩ := h
  cases c with
  | mk i w =>
    dsimp only at e g
    subst i
    cases w with
    | nil => exact False.elim (stationary p z j old f g)
    | cons b w =>
      rw [Duet.nextSlot,(follow ..).mp g]
      refine ⟨j+1,old || !(emit p j b).isEmpty,Fin.ext (rotation p j),rfl,?_⟩
      cases b <;> simp [next,emit]

theorem Track.step (h : Track z c a d) (l : ¬halted c) : ∃ f, Follow z a d f := by
  obtain ⟨j,old,_,rfl,rfl⟩ := h
  cases e : c.tape with
  | nil => exact False.elim (l e)
  | cons b w => exact ⟨_,(follow ..).mpr rfl⟩

inductive PulseAt (z : Nat) : Nat → Slot p → Station p → Prop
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
  ∃ n, PulseAt z n (slot p 0) (start p x)

theorem exact (p : Target) (z : Nat) (w : Word) (n : Nat) :
    PulseAt z n (slot p 0) (start p ((code p z).row w)) ↔
      p.marked (iterateSource next (initial p.prog w) n) :=
  (first p z w).pulse n

theorem correct (p : Target) (z : Nat) (w : Word) :
    alarm p z ((code p z).row w) ↔ Halts next p.marked (initial p.prog w) :=
  exists_congr (exact p z w)

theorem compact (p : Target) (w : Word) :
    alarm p 0 ((code p 0).row w) ↔ Halts next p.marked (initial p.prog w) :=
  correct p 0 w

theorem packed (p : Target) (w : Word) :
    alarm p (program p) (input p w) ↔ Halts next p.marked (initial p.prog w) :=
  correct p (program p) w

end Rule30.Rotor.Front.Pair.Compass.Bell.Heads
