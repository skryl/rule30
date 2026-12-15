import Rule30.CompassSieveShift

/-!
The offset and mask are effectively determined by the common width.
Neither operand occurs in the search. The finite pattern is tested in
a blank panel, beyond every successful computation of this width.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Sieve

open Abacus (Word)
open Queue (panel)
open Queue.Mask (isolated masks listed)

structure Plan where
  mask : Word
  offset : Nat

def q := panel table
def rank (n : Nat) (v : Plan) := depth n v.mask.length
def age (n : Nat) (v : Plan) := 2^(rank n v+2)+v.offset

def valid (n : Nat) (v : Plan) :=
  0<stride n v.mask ∧
  isolated q (rank n v) (2*base n) (age n v) (stride n v.mask)

def test (n : Nat) (v : Plan) :=
  let read := Queue.Degree.tap q (rank n v)
  let s := stride n v.mask
  decide (0<s) && read (age n v) &&
    (List.range (2*base n)).all (fun i => !(read (age n v+(i+1)*s)))

theorem spec (n : Nat) (v : Plan) : test n v=true ↔ valid n v := by
  simp only [test,valid,isolated,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
    List.mem_range,Bool.not_eq_true']
  constructor
  · rintro ⟨⟨a,b⟩,d⟩
    refine ⟨a,b,?_⟩
    rintro (_|i) l h
    · omega
    exact d i h
  rintro ⟨a,b,d⟩
  exact ⟨⟨a,b⟩,fun i h => d (i+1) (by omega) h⟩

theorem possible (n : Nat) : ∃ v, valid n v := by
  obtain ⟨h,g⟩ := Queue.Mask.isolate (base n) (2*base n) (highBase n)
  obtain ⟨a,d,b,v,x⟩ := g q _ (2^(depth n h+2)) (available n h)
  obtain ⟨u,e,rfl⟩ := v
  subst h
  exact ⟨⟨u,a⟩,b,x⟩

def batch (i : Nat) : List Plan :=
  (List.range (i+1)).flatMap fun h => (masks h).flatMap fun u =>
    (List.range (i+1)).map fun a => ⟨u,a⟩

theorem present (v : Plan) : v∈batch (v.mask.length+v.offset) := by
  apply List.mem_flatMap.mpr
  refine ⟨v.mask.length,List.mem_range.mpr (by omega),List.mem_flatMap.mpr ?_⟩
  exact ⟨v.mask,listed _,List.mem_map.mpr ⟨v.offset,List.mem_range.mpr (by omega),rfl⟩⟩

def attempt (n i : Nat) := (batch i).find? (test n)

theorem succeeds (n : Nat) : ∃ i, (attempt n i).isSome=true := by
  obtain ⟨v,d⟩ := possible n
  refine ⟨v.mask.length+v.offset,?_⟩
  cases e : attempt n (v.mask.length+v.offset) with
  | some _ => rfl
  | none => exact False.elim ((List.find?_eq_none.mp e _ (present v)) ((spec ..).mpr d))

def choose (n : Nat) : Plan :=
  let h := Queue.Mask.search (fun i => (attempt n i).isSome) 0 (succeeds n) (by omega)
  (attempt n h.val).get h.property

theorem chosen (n : Nat) : valid n (choose n) := by
  let h := Queue.Mask.search (fun i => (attempt n i).isSome) 0 (succeeds n) (by omega)
  apply (spec ..).mp
  have e : attempt n h.val=some (choose n) := (Option.some_get h.property).symm
  exact List.find?_some (p:=test n) e

end Rule30.Rotor.Front.Pair.Compass.Sieve
