import Rule30.CompassBellHeadsWalk

/-!
The two heads of a reader meet at every new record. Only a
five-bit colour is needed at the record itself. Emptiness is
available there immediately, even during initialization. On a
main read the trial head can visit the head and gate cells on
its first strobe while the reference stays in place.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Heads
open HeadPilot (q live marker)
open Plan (Target)
open Pulse (Word)
open Ring.Peak (Link jump crest)
open Queue.Half (links)
open Duet (Slot slot Drive delayed desk)

variable {p : Target} {x y : Row} {s t u z j : Nat} {a : Slot p}

def vacant (o : Bool) (x : Row) := decide (marker x=sign o)

theorem vacancy (p : Target) (z j : Nat) (w : Word) :
    vacant (odd j) (delayed p z j w)=w.isEmpty := by
  have e := residue p z j w
  have f := alternates j
  have g : sign (odd j)<13 := by cases odd j <;> decide
  rw [vacant,delayed,HeadPilot.read,Bool.eq_iff_iff,decide_eq_true_eq]
  cases w with
  | nil =>
    simp only [List.head?_nil,label] at e
    exact ⟨fun _ => rfl,fun _ => by omega⟩
  | cons b w =>
    rw [Nat.add_mod,e,f,List.head?_cons,List.isEmpty_cons]
    cases armed p j <;> cases odd j <;> cases b <;> decide

theorem resume (o : Bool) (x : Row) :
    Ruler.frame (Ruler.frame (Duet.screen o x) 1) (31-Duet.wait o)=q.after x 1 := by
  rw [Duet.screen,←Ruler.add,←Ruler.add,
    show Duet.wait o+(1+(31-Duet.wait o))=32 by have := Duet.short o;omega]
  rfl

inductive Read (x : Row) : Nat → Nat → Prop
  | hit {t u} : hop x t u → Crest.unitJump (jump x t u) → Read x t u
  | more {t u v} : hop x t u → ¬Crest.unitJump (jump x t u) →
      Read x u v → Read x t v

theorem read (a : 0<s) (f : crest (live s) t) :
    Read (live s) t u ↔ ∃ h g, Crest.Fetch (live s) t u h g := by
  constructor
  · intro r
    induction r with
    | hit m j => exact ⟨_,_,.get ((link a f).mp m) j⟩
    | more m j _ ih =>
      have l := (link a f).mp m
      obtain ⟨_,_,e⟩ := ih l.last
      exact ⟨_,_,.more l j e⟩
  rintro ⟨_,_,h⟩
  induction h with
  | get m j => exact .hit ((link a f).mpr m) j
  | more m j _ ih => exact .more ((link a f).mpr m) j (ih m.last)

def Pop (x y : Row) := ∃ t, Read x 0 t ∧ y=q.after x t

theorem pop (p : Target) (z j : Nat) (b : Bool) (w : Word) (y : Row) :
    Pop (delayed p z j (b::w)) y ↔ y=delayed p z (j+1) w := by
  have f (t : Nat) : Read (delayed p z j (b::w)) 0 t ↔
      ∃ h g, Crest.Fetch (delayed p z j (b::w)) 0 t h g :=
    read (Duet.arrival p z j b w).positive (fun _ e => absurd e (Nat.not_lt_zero _))
  constructor
  · rintro ⟨t,h,e⟩
    obtain ⟨_,_,r⟩ := (f t).mp h
    exact ((Duet.pop ..).mp ⟨_,_,r,e⟩).2
  intro e
  obtain ⟨t,_,r,k⟩ := (Duet.pop p z j b w w.head? y).mpr ⟨rfl,e⟩
  exact ⟨t,(f t).mpr ⟨_,_,r⟩,k⟩

theorem count (a : 0<s) (n : Nat) (f : crest (live s) t) :
    links (hop (live s)) n t u ↔ links (Link (live s)) n t u := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    rw [links,links]
    refine exists_congr (fun i => ?_)
    rw [link a f]
    exact and_congr_right fun g => ih g.last

def prepare (z : Nat) (x y : Row) :=
  ∃ t, links (hop x) (Duet.extra z) 0 t ∧ y=q.after x t

theorem prepared (p : Target) (z j : Nat) (y : Row) :
    prepare z (delayed p z j []) y ↔ y=Duet.signal z j := by
  rw [←Duet.prepared p z j y,prepare,Duet.prepare,delayed]
  have pos : 0<launch p z j []+unit j := Nat.add_pos_right _ (positive j)
  exact exists_congr fun _ => and_congr_left fun _ =>
    count pos _ (fun _ e => absurd e (Nat.not_lt_zero _))

inductive Lead (z : Nat) : Slot p → Row → Row → Slot p → Prop
  | stop {a x y} : vacant a.odd x=true → prepare z x y → Lead z a x y a
  | pop {a b x u y} : vacant a.odd x=false → Pop x u →
      Lead z a.next u y b → Lead z a x y b

theorem lead (p : Target) (z j : Nat) (w : Word) (x : Row) (a : Slot p) :
    Lead z (slot p j) (delayed p z j w) x a ↔
      x=Duet.signal z (j+w.length) ∧ a=slot p (j+w.length) := by
  induction w generalizing j with
  | nil =>
    constructor
    · intro h
      cases h with
      | stop _ u => exact ⟨(prepared ..).mp u,rfl⟩
      | pop e _ _ => simp [slot,vacancy] at e
    rintro ⟨rfl,rfl⟩
    exact .stop (vacancy ..) ((prepared ..).mpr rfl)
  | cons b w ih =>
    rw [List.length_cons,show j+(w.length+1)=j+1+w.length by omega]
    constructor
    · intro h
      cases h with
      | stop e _ => simp [slot,vacancy] at e
      | pop _ g r =>
        obtain rfl := (pop ..).mp g
        rw [Duet.nextSlot] at r
        exact (ih _).mp r
    intro e
    refine .pop (vacancy ..) ((pop ..).mpr rfl) ?_
    rw [Duet.nextSlot]
    exact (ih _).mpr e

end Rule30.Rotor.Front.Pair.Compass.Bell.Heads
