import Rule30.CompassBellHeadsTransfer

/-!
Defer the initial pass over the tape until the first actual write.
Up to that point all three heads move together between reads. For
a first write one head stays at the surviving tape while the other
two find the auxiliary clock. Later writes use the existing clock.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Heads
open Plan (Target)
open Pulse (Word)
open Duet (Slot slot delayed)

variable {p : Target}

abbrev End (p : Target) := Option (Row × Slot p)

structure Station (p : Target) where
  main : Row
  aux : End p

def station (p : Target) (z j : Nat) (w : Word) (old : Bool) : Station p :=
  ⟨delayed p z j w,
    if old then some (Duet.signal z (j+w.length),slot p (j+w.length)) else none⟩

inductive Gather (z : Nat) (a : Slot p) (x : Row) :
    End p → Row → Row → Slot p → Prop
  | first {e k} : Lead z a x e k → Gather z a x none e e k
  | again {e k} : Gather z a x (some (e,k)) x e k

inductive Write (z : Nat) (a : Slot p) : Word → Bool → Station p → Station p → Prop
  | done {d l} : Write z a [] l d d
  | more {d f l b w r e k y h v} : Gather z a d.main d.aux r e k →
      Transfer k z l b d.main r e y h v →
      Write z a w false ⟨y,some (v,k.next)⟩ f → Write z a (b::w) l d f

theorem gather (p : Target) (z j : Nat) (w : Word) (old : Bool)
    (r e : Row) (k : Slot p) :
    let d := station p z j w old
    Gather z (slot p j) d.main d.aux r e k ↔
      r=(if old then delayed p z j w else Duet.signal z (j+w.length)) ∧
      e=Duet.signal z (j+w.length) ∧ k=slot p (j+w.length) := by
  cases old with
  | false =>
    constructor
    · intro h
      cases h with
      | first g =>
        obtain ⟨rfl,rfl⟩ := (lead ..).mp g
        exact ⟨rfl,rfl,rfl⟩
    rintro ⟨rfl,rfl,rfl⟩
    exact .first ((lead ..).mpr ⟨rfl,rfl⟩)
  | true =>
    constructor
    · intro h;cases h;exact ⟨rfl,rfl,rfl⟩
    rintro ⟨rfl,rfl,rfl⟩
    exact .again

theorem appended (p : Target) (z j : Nat) (w : Word) (b : Bool) :
    (⟨delayed p z j (w++[b]),some (Duet.signal z (j+w.length+1),(slot p (j+w.length)).next)⟩ :
      Station p)=station p z j (w++[b]) true := by
  simp only [station,Duet.nextSlot,List.length_append,List.length_singleton,Nat.add_assoc,ite_true]

theorem write (p : Target) (z j : Nat) (a : 0<j) (w v : Word) (old : Bool) (f : Station p) :
    Write z (slot p j) v w.isEmpty (station p z j w old) f ↔
      f=station p z j (w++v) (old || !v.isEmpty) := by
  induction v generalizing old w with
  | nil =>
    simp only [List.append_nil,List.isEmpty_nil,Bool.not_true,Bool.or_false]
    constructor
    · intro h;cases h;rfl
    rintro rfl
    exact .done
  | cons b v ih =>
    have e : (w++[b]).isEmpty=false := by cases w <;> rfl
    have h := ih (w++[b]) true
    rw [e,List.append_assoc,List.cons_append,List.nil_append,Bool.true_or] at h
    rw [List.isEmpty_cons,Bool.not_false,Bool.or_true]
    let r := if old then delayed p z j w else Duet.signal z (j+w.length)
    have pos : r=delayed p z j w ∨ r=Duet.signal z (j+w.length) := by
      unfold r;split <;> simp
    have move := fun y u x => release p z j a w b r y u x pos
    constructor
    · intro g
      cases g with
      | more c t l =>
        obtain ⟨rfl,rfl,rfl⟩ := (gather ..).mp c
        obtain ⟨rfl,rfl,rfl⟩ := (move ..).mp t
        rw [appended] at l
        exact h.mp l
    intro g
    refine .more ((gather ..).mpr ⟨rfl,rfl,rfl⟩)
      ((move ..).mpr ⟨rfl,rfl,rfl⟩) ?_
    rw [appended]
    exact h.mpr g

def Follow (z : Nat) (a : Slot p) (d f : Station p) :=
  vacant a.odd d.main=false ∧
    ∃ y, Pop d.main y ∧
      Write z a.next (a.rule (Duet.bit a.odd d.main)) (vacant a.next.odd y)
        {d with main:=y} f

theorem stationary (p : Target) (z j : Nat) (old : Bool) (f : Station p) :
    ¬Follow z (slot p j) (station p z j [] old) f := by
  simp [Follow,slot,station,vacancy]

theorem afterPop (p : Target) (z j : Nat) (b : Bool) (w : Word) (old : Bool) :
    {station p z j (b::w) old with main:=delayed p z (j+1) w}=
      station p z (j+1) w old := by
  simp only [station,List.length_cons,show j+(w.length+1)=j+1+w.length by omega]

theorem follow (p : Target) (z j : Nat) (b : Bool) (w : Word) (old : Bool) (f : Station p) :
    Follow z (slot p j) (station p z j (b::w) old) f ↔
      f=station p z (j+1) (w++emit p j b) (old || !(emit p j b).isEmpty) := by
  have g : vacant (slot p j).odd (station p z j (b::w) old).main=false :=
    vacancy p z j (b::w)
  have r : (slot p j).rule (Duet.bit (slot p j).odd (station p z j (b::w) old).main)=
      emit p j b := by
    change (slot p j).rule (Duet.bit (odd j) (delayed p z j (b::w)))=_
    rw [Duet.head];rfl
  have v : vacant (slot p (j+1)).odd (delayed p z (j+1) w)=w.isEmpty := vacancy ..
  rw [Follow,and_iff_right g,r,Duet.nextSlot]
  constructor
  · rintro ⟨y,k,a⟩
    obtain rfl := (pop ..).mp k
    rw [v,afterPop] at a
    exact (write _ _ _ (by omega) _ _ _ _).mp a
  intro h
  refine ⟨_,(pop ..).mpr rfl,?_⟩
  rw [v,afterPop,write _ _ _ (by omega)]
  exact h

end Rule30.Rotor.Front.Pair.Compass.Bell.Heads
