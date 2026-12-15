import Rule30.CompassBellSyncTransfer

/-!
A full instruction on the current row. Each pass, including the
extra passes needed for a long appendant, reads the true updated
survivor. Only the two finite cyclic slots survive between reads.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Sync
open Plan (Target)
open Pulse (Word)
open HeadPilot (q live)
open Duet (Slot slot nextSlot)

variable {p : Target}

inductive Write (z : Nat) (a : Slot p) : Word → Bool → Desk p → Desk p → Prop
  | done {l d} : Write z a [] l d d
  | more {f d l b w y} : Transfer a d.tail z l b d.row y →
      Write z a w false ⟨y,d.tail.next⟩ f → Write z a (b::w) l d f

theorem appended (p : Target) (z j : Nat) (w : Word) (b : Bool) :
    (⟨rowAt p z j (w++[b]),(desk p z j w).tail.next⟩ : Desk p)=
      desk p z j (w++[b]) := by
  simp only [desk,nextSlot,endAdd]

theorem write (p : Target) (z j : Nat) (a : 0<j) (w v : Word) (f : Desk p) :
    Write z (slot p j) v w.isEmpty (desk p z j w) f ↔ f=desk p z j (w++v) := by
  induction v generalizing w with
  | nil =>
    rw [List.append_nil]
    constructor
    · intro h;cases h;rfl
    rintro rfl
    exact .done
  | cons b v ih =>
    have e : (w++[b]).isEmpty=false := by cases w <;> rfl
    have h := ih (w++[b])
    rw [e,List.append_assoc,List.cons_append,List.nil_append] at h
    constructor
    · intro g
      cases g with
      | more t u =>
        obtain rfl := (transfer p z j a w b _).mp t
        rw [appended] at u
        exact h.mp u
    intro g
    refine .more ((transfer p z j a w b _).mpr rfl) ?_
    rw [appended]
    exact h.mpr g

def Follow (z : Nat) (a : Slot p) (d f : Desk p) :=
  vacant (tint z d.tail.odd) a.odd d.row=false ∧
    ∃ t, Read d.row 0 t ∧
      Write z a.next (a.rule (bit z a.odd d.tail.odd d.row))
        (vacant (tint z d.tail.odd) a.next.odd (q.after d.row t))
        ⟨q.after d.row t,d.tail⟩ f

theorem stationary (p : Target) (z j : Nat) (f : Desk p) :
    ¬Follow z (slot p j) (desk p z j []) f := by
  intro h
  exact Bool.false_ne_true (h.1.symm.trans (show _=true from empty p z j []))

theorem pop (p : Target) (z j : Nat) (b : Bool) (w : Word) (t : Nat) :
    Read (rowAt p z j (b::w)) 0 t ↔ t=Duet.travel p j b w :=
  digit b (.inr rfl) t

theorem suffix (p : Target) (z j : Nat) (b : Bool) (w : Word) :
    q.after (rowAt p z j (b::w)) (Duet.travel p j b w)=rowAt p z (j+1) w := by
  rw [rowAt,surviving,endPop,rowAt]

theorem follow (p : Target) (z j : Nat) (b : Bool) (w : Word) (f : Desk p) :
    Follow z (slot p j) (desk p z j (b::w)) f ↔
      f=desk p z (j+1) (w++emit p j b) := by
  have g : vacant (tint z (odd (j+(b::w).length))) (odd j) (rowAt p z j (b::w))=false :=
    empty p z j (b::w)
  have r : (slot p j).rule b=emit p j b := rfl
  simp only [Follow,desk,slot] at *
  simp only [g,true_and,pop,exists_eq_left,head,r,suffix]
  change Write z (slot p j).next (emit p j b)
    (vacant (tint z (odd (j+(b::w).length))) (slot p j).next.odd (rowAt p z (j+1) w))
    ⟨rowAt p z (j+1) w,slot p (j+(b::w).length)⟩ f ↔ _
  rw [nextSlot,endPop,show (slot p (j+1)).odd=odd (j+1) from rfl,empty]
  exact write p z (j+1) (by omega) w (emit p j b) f

end Rule30.Rotor.Front.Pair.Compass.Bell.Sync
