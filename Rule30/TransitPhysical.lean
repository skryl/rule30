import Rule30.TransitEquivalence

/-!
Physical interpretation on two blank tails. The exterior begins at
site 1. The m input bits occupy 0, −1, …, 1−m. At tick t read them at
t, t−1, …, t+1−m.
-/
namespace Rule30.Transit
open Arithmetic

def seed (m : Nat) (x : X) (a : Tape) : Row := fun i =>
  if 0 < i then x.val (i-1).toNat else if (-i).toNat < m then a (-i).toNat else false

theorem finite (m : Nat) (x : X) :
    ∃ n : Nat, ∀ a i, i ≤ -(m:Int) ∨ (n:Int) < i → seed m x a i = false := by
  obtain ⟨n,h⟩ := x.property
  refine ⟨n,fun a i q => ?_⟩
  unfold seed
  split
  · exact h _ (by omega)
  · rw [if_neg (by omega)]

theorem exterior (m : Nat) (x : X) (a : Tape) (t i : Nat) :
    run (seed m x a) t (t+1+(i:Int)) = (steps x t).val i := by
  induction t generalizing i with
  | zero =>
    simp only [run,seed,steps]
    rw [if_pos (by omega),show (((0:Nat):Int)+1+(i:Int)-1).toNat=i by omega]
  | succ t ih =>
    rw [run]
    unfold step localRule
    change _ = ((steps x t).val i ^^ ((steps x t).val (i+1) || (steps x t).val (i+2)))
    rw [← ih i,← ih (i+1),← ih (i+2)]
    congr 2 <;> first | omega | (congr 1 <;> omega)

theorem traced (m : Nat) (x : X) (a : Tape) (t : Nat) :
    trace (seed m x a) 0 t = path x t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [trace,ih,path_add x t 1,path,path]
    have e : edge (seed m x a) 0 t = key (steps x t) := by
      unfold edge Cascade.frame key
      rw [← exterior m x a t 0,← exterior m x a t 1]
      congr 2 <;> omega
    rw [e]

theorem register (m : Nat) (x : X) (a : Tape) (t i : Nat) (hi : i < m) :
    run (seed m x a) t (t-(i:Int)) = scan (path x t) a i := by
  have d : Agree m (strip (seed m x a) 0 0) a := by
    intro j hj
    unfold strip Cascade.frame seed
    rw [run,if_neg (by omega),show (-(0+((0:Nat):Int)-(j:Int))).toNat = j by omega,
      if_pos hj]
  have eq := (packet (path x t)).preserve d i hi
  rw [← traced m x a,physical] at eq
  simpa [strip,Cascade.frame,traced] using eq

def Physical : Prop :=
  ∀ m, ∃ x : X, ∀ w : Word, ∃ t : Nat, ∀ a i, i < m →
    run (seed m x a) t (t-(i:Int)) = scan w a i

theorem physical_iff_coverage : Physical ↔ Coverage := by
  constructor
  · intro a m
    obtain ⟨x,h⟩ := a m
    refine ⟨x, fun w => ?_⟩
    obtain ⟨t,e⟩ := h w
    exact ⟨t,fun b i hi => (register m x b t i hi).symm.trans (e b i hi)⟩
  · intro a m
    obtain ⟨x,h⟩ := a m
    refine ⟨x, fun w => ?_⟩
    obtain ⟨t,e⟩ := h w
    exact ⟨t,fun b i hi => (register m x b t i hi).trans (e b i hi)⟩

/-- Arbitrary finite-width action coverage on blank tails is equivalent
to plain prefix-to-prefix transitivity of the exterior. -/
theorem physical_iff : Physical ↔ Transitive := physical_iff_coverage.trans coverage_iff

/-- Equivalently, one additional bit can flip on a local return. -/
theorem physical_iff_localFlip : Physical ↔ LocalFlip :=
  physical_iff.trans localFlip_iff.symm

theorem ReturnFlip.physical (h : ReturnFlip) : Physical :=
  physical_iff_coverage.mpr h.coverage

end Rule30.Transit
