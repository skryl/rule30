import Rule30.QuickLibraryCourierWrite

/-!
A controlled comparison starts with either the literal payload or
just one computed bit at tick 32 reversed. In both comparisons the
destination sees the same three inputs before choosing a record.
-/
namespace Rule30.Quick.Seven.Library.Courier
open Braid Seal

structure Delivery (x y : Row) (r : Int) (t : Nat) (j : Int) (d : Distance) (q b : Bool) : Prop where
  place : r=j-↑d.val
  first : WideDrive x r t j q b
  other : WideDrive y r t j q (!b)
  common : ∀ s≤delay d q, ∀ i≤r, moving x s i=moving y s i

variable {x y : Row} {r j : Int} {t : Nat} {q b i l : Bool} {d : Distance}

theorem Delivery.inputs (h : Delivery x y r t j d q b) :
    atDate x r (script d q).beginAt=atDate y r (script d q).beginAt := by
  have c := (chronology d q).1
  rw [atDate,atDate,Seal.read,Seal.read,h.common _ c _ (by omega),h.common _ c _ (by omega),
    h.common _ c _ (by omega)]

theorem Delivery.writes (h : Delivery x y r t j d q b) :
    let a := script d q
    let v := b ^^ a.invert
    let data := atDate x r a.beginAt
    let w := atDate x r a.writeAt
    let w' := atDate y r a.writeAt
    let z := atDate x r a.closeAt
    let z' := atDate y r a.closeAt
    x (slot j q)=b ∧ y (slot j q)=(!b) ∧
    Performs x r a b ∧ Performs y r a (!b) ∧
    (w'.1,w'.2.1)=(!w.1,!w.2.1) ∧
    record v w=(!record v data) ∧ record (!v) w=record (!v) data ∧
    (z'.1,z'.2.1)=(z.1,z.2.1) := by
  have h₁ := h.first.perform h.place
  have h₂ := h.other.perform h.place
  have le : r≤j := by have := h.place; omega
  refine ⟨h.first.drive.raw le,h.other.drive.raw le,h₁,h₂,?_⟩
  unfold Performs Implements at h₁ h₂
  dsimp only at h₁ h₂ ⊢
  rw [←h.inputs] at h₂
  have pair (v : Bool) (a c : Bits) (h : c.1=(a.1 ^^ v)) (g : c.2.1=(a.2.1 ^^ (!v))) :
      record v c=(!record v a) ∧ record (!v) c=record (!v) a := by
    cases v <;> simp [record,h,g]
  have inv (a b v : Bool) : (a ^^ ((!b) ^^ v))=(!(a ^^ (b ^^ v))) ∧
      (a ^^ (!((!b) ^^ v)))=(!(a ^^ (!(b ^^ v)))) := by decide +revert
  have p := pair _ _ _ h₁.1 h₁.2.1
  refine ⟨?_,p.1,p.2,?_⟩
  · rw [h₁.1,h₂.1,h₁.2.1,h₂.2.1,(inv _ _ _).1,(inv _ _ _).2]
  rw [h₁.2.2.2.1,h₂.2.2.2.1,h₁.2.2.2.2,h₂.2.2.2.2]

def contact (j r : Int) := 40+8*hops j r

def point (j r : Int) := edge (j-65) (hops j r)

def steering (j r : Int) (i l : Bool) := turn (command i l) (hops j r)

def value (j r : Int) (i l b : Bool) := carry (command i l) b (hops j r)

def intervene (x : Row) (j : Int) (i l : Bool) := Seal.edit (moving x 32) (origin j i l)

theorem Program.literal_input (h : Program x j r i l b) (far : 108≤hops j r) :
    Delivery (moving x (contact j r)) (moving (Seal.edit x (j+8)) (contact j r))
      r (contact j r) (point j r) (residue j r) (steering j r i l) (value j r i l b) := by
  refine ⟨split h.2.1,h.wide _ far,?_,fun k hk v hv => ?_⟩
  · have a := h.edit.wide _ far
    rw [opposite] at a
    exact a
  rw [←moving_add,←moving_add]
  apply h.compare.preserved _ _ _ hv
  unfold flight contact arrival
  unfold steering at hk
  omega

theorem Program.computed (h : Program x j r i l b) (far : 108≤hops j r) :
    moving x 32 (origin j i l)=send (i || l) b ∧
    Delivery (moving x (contact j r)) (moving (intervene x j i l) (contact j r-32))
      r (contact j r) (point j r) (residue j r) (steering j r i l) (value j r i l b) := by
  have le := h.2.1
  refine ⟨h.begin.raw (by omega),split le,h.wide _ far,?_,?_⟩
  · have z := (switched h.1 i l b).rest _ far
    rw [←moving_add,opposite,show 872+8*(hops j r-108)=contact j r-32 by unfold contact; omega] at z
    have a : Upper r (intervene x j i l) (trial j i l b) := by
      intro v hv
      rw [intervene,trial,Seal.edit,Seal.edit,above h.2.2 32 v hv]
    exact ⟨_,z,above a _⟩
  have a := (h.begin.compare (by omega)).next (by omega)
  rw [←moving_add,show j-52-13=j-65 by omega,
    show send (i || l) (send (i || l) b)=b by cases b <;> cases (i || l) <;> rfl] at a
  have d := (a.go (hops j r) (by have := split le; omega)).transfer (split le)
  rw [←moving_add,←moving_add (Seal.edit _ _),
    show 8+8*hops j r=contact j r-32 by unfold contact; omega] at d
  exact d.preserved

end Rule30.Quick.Seven.Library.Courier
