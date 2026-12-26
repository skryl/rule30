import Rule30.SuccinctComplexPulse

/-!
Binary addresses in high-to-low order. The innermost lookup chooses
one padded matrix slot. The successive four-bit lookups apply low-first
table transitions. The three lowest bits index an enabled octet.
-/
namespace Rule30.Succinct.Complex.Nor
open Complexity.Packed
open Complexity.Packed.Binary
set_option maxHeartbeats 2900000
set_option Elab.async false
variable {σ α : Type}

theorem split (k n : Nat) : assignments (k+n)=
    (assignments k).flatMap (fun u => (assignments n).map (u++·)) := by
  induction k with
  | zero => simp [assignments]
  | succ k ih =>
    conv => rhs; rw [assignments]
    rw [Nat.succ_add,assignments,ih,List.map_flatMap,List.map_flatMap,
      List.flatMap_append,List.flatMap_map,List.flatMap_map]
    simp only [List.map_map,Function.comp_def,List.cons_append]

theorem concat (l : List σ) (f g : σ → List α) (h : ∀x∈l,f x=g x) :
    l.flatMap f=l.flatMap g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons,List.flatMap_cons,h a (by simp),ih (by intro x e;exact h x (by simp [e]))]

theorem list (k : Nat) (u : List σ) (f : σ) (e : u.length=2^k) :
    (assignments k).map (fun v => u[value v]?.getD f)=u := by
  have a := order k
  rw [←e] at a
  change (assignments k).map ((fun j : Nat => u[j]?.getD f) ∘ value)=_
  rw [←List.map_map,a]
  apply List.ext_getElem
  · rw [List.length_map,List.length_range]
  intro j _ h
  rw [List.getElem_map,List.getElem_range,List.getElem?_eq_getElem h]
  rfl

def lookup (xs : List (Option σ)) (v : List Bool) := xs[value v]?.getD none

def shift (g : Low.Layer σ) (v : List Bool) (x : Option σ) :=
  Bottom.step (lookup (Binary.fill 16 g) v) x

def follow (s : List σ) (k : Nat) : List (Low.Layer σ) → List Bool → Option σ
  | [], v => lookup (Binary.fill (2^k) s) v
  | g::gs, v => shift g (v.take 4) (follow s k gs (v.drop 4))

def depth (k : Nat) (gs : List (Low.Layer σ)) := 4*gs.length+k

theorem digitOrder (s : List σ) (k : Nat) (gs : List (Low.Layer σ))
    (l : s.length≤2^k) (u : ∀g∈gs,g.length≤16) :
    (assignments (depth k gs)).map (follow s k gs)=Bottom.digits s k gs := by
  induction gs with
  | nil =>
    rw [show depth k ([] : List (Low.Layer σ))=k by simp [depth]]
    exact list _ _ none (Binary.filled _ l)
  | cons g gs ih =>
    have a := list 4 (Binary.fill 16 g) none (Binary.filled _ (u g (by simp)))
    have r := ih (by intro h j;exact u h (by simp [j]))
    rw [show depth k (g::gs)=4+depth k gs by unfold depth;rw [List.length_cons];omega,
      split,List.map_flatMap,Bottom.digits,←a,List.flatMap_map,←r]
    apply concat
    intro v h
    have e := digits _ v h
    rw [List.map_map,List.map_map]
    apply List.map_congr_left
    intro w _
    simp only [Function.comp_apply,follow,List.take_left' e,List.drop_left' e,shift,lookup]

theorem octets (f : σ → Complexity.Balanced.Op) (x : Option σ) :
    (assignments 3).map (fun v => read (spell (Binary.output f x)) (value v))=
      spell (Binary.output f x) := by
  exact list _ _ false (by cases Binary.output f x <;> rfl)

end Rule30.Succinct.Complex.Nor
