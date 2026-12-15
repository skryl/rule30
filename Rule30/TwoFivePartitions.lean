import Rule30.TwoFiveClasses

/-!
There are two maximal observable partitions. Each has four classes.
The upper bound from row collisions is sharp even for non-Boolean
observations, via a fixed window of five cells on the second row.
-/
namespace Rule30.Two.Feedback.Five.Classes
open Packet Routing.Op Plan.Packed

def rep (b : Bool) (u : Triple) : Triple :=
  if u=0 then 0 else if u=4 then 4 else
    if u=2 ∨ u=6 ∨ (u=1 ∧ b=true) then 2 else 3

private def left (b : Bool) : Nat := if b then 12 else 0

private def decode (b : Bool) (z : Nat) : Triple :=
  if b then
    if z=4 then 4 else if z%16=14 then 2 else if z%8=2 then 3 else 0
  else if z%16=12 then 4 else if z%8=6 then 2 else if z%2=1 then 3 else 0

private theorem valid (b : Bool) (u : Triple) (j : Fin 4) :
    decode b (evolve (join 1 4 (left b) (join 1 3 u.val j.val)) 2 % 32)=rep b u := by
  decide +revert +kernel

private def blank (b : Bool) : Row := fun i => (left b).testBit (i+4).toNat
private def extract (b : Bool) (y : Row) := decode b (pack (fun i => y (-2+i)) 5)

theorem recover {x : Row} {b : Bool} {u : Triple} (h : LeftEq x (blank b))
    (a : Has x 0 3 u.val) : extract b (run x 2)=rep b u := by
  have g : Has x (-4) 4 (left b) := by
    intro i hi
    rw [h _ (by omega),blank,show (-4+(i:Int)+4).toNat=i by omega]
  let e : Fin 4 := ⟨pack (fun i => x (3+i)) 2,pack_lt _ _⟩
  have t : Has x (0+↑(3:Nat)) 2 e.val := by
    intro i hi
    simp [e,pack_bit,hi]
  have f := (g.append (a.append t)).after (m:=5) 2 (by decide)
  rw [extract,← valid b u e]
  congr 1
  change _ = _ % 2^5
  apply Nat.eq_of_testBit_eq
  intro i
  rw [pack_bit,Nat.testBit_mod_two_pow]
  by_cases hi : i<5
  · rw [f i hi]
    rfl
  rw [decide_eq_false hi,Bool.false_and,Bool.false_and]

theorem partition {α : Type} {f : Triple → α} (h : Legal f) :
    ∃ b, ∀ u, f (rep b u)=f u := by
  obtain ⟨d,e,g,h⟩ := h
  have values (u : Triple) :
      u=0 ∨ u=1 ∨ u=2 ∨ u=3 ∨ u=4 ∨ u=5 ∨ u=6 ∨ u=7 := by decide +revert +kernel
  rcases h with h|h
  · refine ⟨false,fun u => ?_⟩
    rcases values u with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      first | exact rfl | exact d | exact e | exact g | exact h.symm
  refine ⟨true,fun u => ?_⟩
  rcases values u with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    first | exact rfl | exact d | exact e | exact g | exact h.symm

theorem arbitrary {α : Type} (f : Triple → α) : Robust f ↔ Legal f := by
  refine ⟨necessary,fun h => ?_⟩
  obtain ⟨b,e⟩ := partition h
  refine ⟨blank b,fun y => f (extract b y),fun _ u a g => ?_⟩
  exact (congrArg f (recover a g)).trans (e u)

end Rule30.Two.Feedback.Five.Classes
