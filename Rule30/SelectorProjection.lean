import Rule30.SelectorPins
import Rule30.FiveFormula

/-!
The data bits occur once each. Changing just one of them changes
exactly one physical cell, independently of the address and of
the fixed continuation. Address wires can repeat. No cell stores
a negation, a gate result, or a function of several inputs.
-/
namespace Rule30.Selector
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field Field.Write
open TwentyThree.ArrayBit.Parallel.Ripple (history)
set_option maxHeartbeats 20000000
set_option maxRecDepth 15000
set_option Elab.async false
set_option exponentiation.threshold 2048

variable {x y s : Tape} {n i j k : Nat} {b c d : Bool}

theorem below (a : Address k) (h : (addresses k)[j]?=some a) :
    dataSite k j<boundary k := by
  have p := (List.getElem?_eq_some_iff.mp h).choose
  rw [size] at p
  have v := Nat.mul_le_mul_left (lengthOf (k+1)) p
  rw [Nat.mul_succ] at v
  have l : 427<lengthOf (k+1) := by unfold lengthOf;omega
  unfold dataSite boundary offset wires
  omega

theorem one (a : Address k) :
    ∃i, i<boundary k ∧ route k i=some (.data a) ∧
      ∀j,route k j=some (.data a) → j=i := by
  obtain ⟨j,hj,e⟩ := List.mem_iff_getElem.mp (present a)
  have h : (addresses k)[j]?=some a := List.getElem?_eq_some_iff.mpr ⟨hj,e⟩
  refine ⟨dataSite k j,below a h,(data_iff _ _).mpr ⟨j,h,rfl⟩,?_⟩
  intro r hr
  obtain ⟨q,t,rfl⟩ := (data_iff _ _).mp hr
  rw [List.getElem?_inj hj (unique k) (h.trans t.symm)]

theorem edit (a : Address k) :
    ∃i, i<boundary k ∧
      (∀ (f : Table k) z s,seed f z s i=f a) ∧
      ∀ (f g : Table k) z s, (∀b,b≠a → f b=g b) →
        ∀j,j≠i → seed f z s j=seed g z s j := by
  obtain ⟨r,l,h,u⟩ := one a
  refine ⟨r,l,fun f z t => raw f z t h,?_⟩
  intro f g z s agree j ne
  cases e : route k j with
  | none => exact background _ _ _ _ _ e
  | some q =>
    rw [raw f z s e,raw g z s e]
    cases q with
    | index => rfl
    | data b =>
      exact agree b (by intro eb;subst b;exact ne (u _ e))

theorem physical_edit (a : Address k) :
    ∃r, -↑(boundary k)≤r ∧ r≤0 ∧ (∀f z, initial f z r=f a) ∧
      ∀ (f g : Table k) z,(∀b,b≠a → f b=g b) →
        ∀j,j≠r → initial f z j=initial g z j := by
  obtain ⟨i,l,h,t⟩ := edit a
  refine ⟨-↑i,by omega,by omega,?_,?_⟩
  · intro f z
    simp [initial,RingScan.row,Nat.le_of_lt l,h]
  intro f g z e j n
  simp only [initial,RingScan.row]
  split
  · rfl
  split
  · exact t f g _ _ e _ (by omega)
  rfl

theorem literal (k : Nat) (j : Int) :
    (∃b,∀ (f : Table k) z,initial f z j=b) ∨
    (∃a,∀ (f : Table k) z,initial f z j=f a) ∨
    (∃q,∀ (f : Table k) z,initial f z j=z q) := by
  by_cases b : j>0 ∨ boundary k<(-j).toNat
  · exact Or.inl ⟨false,fun f z => finite f z j (by omega)⟩
  have e (f : Table k) (z : Address k) :
      initial f z j=seed f z (fun _ => false) (-j).toNat := by
    rw [initial,RingScan.row,if_neg (by omega),if_pos (by omega)]
  cases h : route k (-j).toNat with
  | none =>
    refine Or.inl ⟨initial (k:=k) (fun _ => false) (fun _ => false) j,?_⟩
    intro f z
    rw [e,e]
    exact background _ _ _ _ _ h
  | some q =>
    cases q with
    | data a => exact Or.inr (Or.inl ⟨a,fun f z => (e f z).trans (raw f z _ h)⟩)
    | index r => exact Or.inr (Or.inr ⟨r,fun f z => (e f z).trans (raw f z _ h)⟩)

theorem projection (f : Table k) (j : Int) :
    Pulse.Five.Simple (fun z => initial f z j) := by
  rcases literal k j with ⟨b,h⟩|⟨a,h⟩|⟨i,h⟩
  · exact Or.inl ⟨b,h f⟩
  · exact Or.inl ⟨f a,h f⟩
  · exact Or.inr ⟨i,h f⟩

end Rule30.Selector
