import Rule30.CompassBellDuetRate

/-!
Each appended bit uses the same six-record operation. After the
first bit the tape is nonempty, including when the pop left an
empty survivor. The auxiliary slot advances once per written bit.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Duet
open Plan (Target)
open HeadPilot (q live)
open Pulse (Word)

variable {p : Target}

structure Drive (p : Target) where
  main : Row
  aux : Row
  tail : Slot p

def desk (p : Target) (z j : Nat) (w : Word) : Drive p :=
  ⟨delayed p z j w,signal z (j+w.length),slot p (j+w.length)⟩

inductive Write (z : Nat) : Word → Bool → Drive p → Drive p → Prop
  | empty {d a} : Write z [] a d d
  | append {d f a b w x y} : Shift (p:=p) d.tail z a b d.main d.aux x y →
      Write z w false ⟨x,y,d.tail.next⟩ f → Write z (b::w) a d f

theorem raised (p : Target) (z j : Nat) (w : Word) (b : Bool) :
    q.after (delayed p z j w) (gain p z (j+w.length) w.isEmpty [b])=
      delayed p z j (w++[b]) := by
  rw [delayed,Ring.advance,Nat.add_right_comm,added,delayed]

theorem first (p : Target) (z j : Nat) (a : 0<j) (w : Word) (b : Bool) (x y : Row) :
    let d := desk p z j w
    Shift d.tail z w.isEmpty b d.main d.aux x y ↔
      x=delayed p z j (w++[b]) ∧ y=signal z (j+w.length+1) := by
  dsimp only [desk]
  rw [shift _ _ _ (by omega),raised]

theorem deskAppend (p : Target) (z j : Nat) (w : Word) (b : Bool) :
    (⟨delayed p z j (w++[b]),signal z (j+w.length+1),(desk p z j w).tail.next⟩ : Drive p)=
      desk p z j (w++[b]) := by
  simp only [desk,nextSlot,List.length_append,List.length_singleton,Nat.add_assoc]

theorem write (p : Target) (z j : Nat) (a : 0<j) (w v : Word) (d : Drive p) :
    Write z v w.isEmpty (desk p z j w) d ↔ d=desk p z j (w++v) := by
  induction v generalizing w with
  | nil =>
    rw [List.append_nil]
    constructor
    · intro h;cases h;rfl
    rintro rfl
    exact .empty
  | cons b v ih =>
    have e : (w++[b]).isEmpty=false := by cases w <;> rfl
    have h := ih (w++[b])
    rw [e,List.append_assoc,List.cons_append,List.nil_append] at h
    constructor
    · intro g
      cases g with
      | append f g =>
        obtain ⟨rfl,rfl⟩ := (first p z j a w b _ _).mp f
        rw [deskAppend] at g
        exact h.mp g
    intro g
    refine .append ((first p z j a w b _ _).mpr ⟨rfl,rfl⟩) ?_
    rw [deskAppend]
    exact h.mpr g

def Follow (z : Nat) (a : Slot p) (d f : Drive p) :=
  emptyBit a.odd d.main=false ∧
    ∃ h y, Pop d.main h y ∧
      Write z (a.rule (bit a.odd d.main)) h.isNone {d with main:=y} f

theorem stationary (p : Target) (z j : Nat) (f : Drive p) :
    ¬Follow z (slot p j) (desk p z j []) f := by
  simp [Follow,slot,desk,empty]

theorem afterPop (p : Target) (z j : Nat) (b : Bool) (w : Word) :
    {desk p z j (b::w) with main:=delayed p z (j+1) w}=desk p z (j+1) w := by
  simp only [desk,List.length_cons,show j+(w.length+1)=j+1+w.length by omega]

theorem follow (p : Target) (z j : Nat) (b : Bool) (w : Word) (d : Drive p) :
    Follow z (slot p j) (desk p z j (b::w)) d ↔
      d=desk p z (j+1) (w++emit p j b) := by
  have g : emptyBit (slot p j).odd (desk p z j (b::w)).main=false := empty p z j (b::w)
  have r : (slot p j).rule (bit (slot p j).odd (desk p z j (b::w)).main)=emit p j b := by
    change (slot p j).rule (bit (odd j) (delayed p z j (b::w)))=_
    rw [head];rfl
  have e : w.head?.isNone=w.isEmpty := by cases w <;> rfl
  rw [Follow,and_iff_right g,r]
  constructor
  · rintro ⟨h,y,k,a⟩
    obtain ⟨rfl,rfl⟩ := (pop p z j b w h y).mp k
    rw [e,afterPop] at a
    exact (write _ _ _ (by omega) _ _ _).mp a
  intro f
  refine ⟨_,_,(pop p z j b w _ _).mpr ⟨rfl,rfl⟩,?_⟩
  rw [e,afterPop,write _ _ _ (by omega)]
  exact f

end Rule30.Rotor.Front.Pair.Compass.Bell.Duet
