import Rule30.CompassBellCrestPotential

/-!
Zero potential covers every aligned program. Multiplication by
the common population residue supplies a potential in the
two-residue family. Both have the common p² bound.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Potential
open Plan (Target)
open Pulse (Word)
open Aligned (originPhase)
open Uniform (Pattern)

variable {p : Target}

theorem constant (u : List p.Phase) (n : Nat) :
    charge (p:=p) (fun _ => n) u=n*u.length := by
  induction u with
  | nil => rfl
  | cons q u ih =>
    change n+charge (p:=p) (fun _ => n) u=_
    rw [ih,List.length_cons,Nat.mul_succ,Nat.add_comm]

def aligned (a : Aligned.Fits p) : Law p where
  weight _ := 0
  φ _ := originPhase p
  lengths := fun q h => by rw [a q h,Nat.zero_mod]
  balance := by
    intro q _ r
    rw [constant,Nat.zero_mul,Aligned.still _ _ _ (Nat.zero_mod _)]

def common (a : Pattern p) : Law p where
  weight _ := a.stride
  φ := Uniform.scale p a.weight
  lengths := a.lengths
  balance := by
    intro q h r
    rw [constant,Uniform.population]
    apply Fin.ext
    simp only [Uniform.scale,Uniform.roll,originPhase,Aligned.shift,Nat.zero_add]
    rw [Nat.mod_add_mod,Nat.mul_mod_mod,Nat.mul_add]
    have e : a.stride*(p.prog.rules q).count true%p.prog.size=
        a.weight*a.stride%p.prog.size := by
      rw [Nat.mul_mod,a.counts q h,←Nat.mul_mod,Nat.mul_comm]
    rw [Nat.add_mod _ (a.stride*_ : Nat),e,←Nat.add_mod]

include p in
theorem commonBound (a : Pattern p) (w : Word) :
    Halts CTS.next p.marked (CTS.initial p.prog w) ↔
    ∃ i<p.prog.size^2,p.reports (Aligned.frame p (p.start w) i) :=
  (common a).bounded w

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Potential
