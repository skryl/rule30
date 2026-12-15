import Rule30.CompassBellCrestRiseBase
import Rule30.CompassBellCrestUniformBase

/-!
Relate the walks exactly to the successive cyclic tag passes,
including the trailing delimiter and the phase at each boundary.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Rise
open Pulse (Word)
open Plan (Target erase)
open Aligned (colours frame Before roots after)

def active (p : Bool) (w : Word) := colours target (phase p) (seed w)

private theorem letter (p b : Bool) :
    target.mark∉colours target (phase p) (token b) ∧
    (colours target (phase p) (token b)).flatMap target.prog.rules=write p b ∧
    Aligned.shift target (phase p) (token b).length=phase (!p) := by
  cases p <;> cases b <;> decide

theorem signs (p : Bool) (w : Word) :
    (target.mark∈active p w ↔ parity p w=true) ∧
    Aligned.shift target (phase p) (seed w).length=phase (parity p w) ∧
    (parity p w=false → (active p w).flatMap target.prog.rules=seed (expand p w)) := by
  induction w generalizing p with
  | nil => cases p <;> unfold active <;> decide
  | cons b w ih =>
    have t := letter p b
    have e : active p (b::w)=colours target (phase p) (token b)++active (!p) w := by
      rw [active,show seed (b::w)=token b++seed w from List.append_assoc ..,
        Aligned.split,t.2.2];rfl
    specialize ih (!p)
    rw [e,parity,List.mem_append,or_iff_right t.1]
    refine ⟨ih.1,?_,?_⟩
    · rw [show seed (b::w)=token b++seed w from List.append_assoc ..,List.length_append,
        show Aligned.shift target (phase p) ((token b).length+(seed w).length)=
          Aligned.shift target (phase (!p)) (seed w).length from ?_,ih.2.1]
      rw [←t.2.2]
      apply Fin.ext
      simp only [Aligned.shift,Nat.mod_add_mod,Nat.add_assoc]
    intro h
    rw [List.flatMap_append,t.2.1,ih.2.2 h,expand,seed,seed,write,body,body,body,
      List.flatMap_append,List.append_assoc]

def Holds (s : target.Frame) (w : Word) := s.q=phase false ∧ erase s.cells=seed w

theorem initial (w : Word) : Holds (target.start (seed w)) w :=
  ⟨rfl,Plan.erase_pack _ _⟩

variable {s : target.Frame} {w : Word}

theorem parityTest (h : Holds s w) : target.reports s ↔ parity false w=true := by
  rw [Aligned.reports,roots,h.1,h.2]
  exact (signs _ _).1

theorem weightTest (h : Holds s w) : target.reports s ↔ weight w%2=1 := by
  have g := odd false w
  rw [parityTest h]
  cases b : parity false w <;> rw [b] at g <;> simp at * <;> omega

theorem next (h : Holds s w) (m : ¬target.reports s) :
    Holds (target.advance s) (expand false w) ∧ 2*weight (expand false w)=5*weight w := by
  have t : parity false w=false := Bool.eq_false_iff.mpr (mt (parityTest h).mpr m)
  have a := signs false w
  refine ⟨⟨?_,?_⟩,?_⟩
  · change after target s=_
    rw [Aligned.sourcePhase,h.1,h.2,a.2.1,t]
  · rw [Uniform.written,roots,h.1,h.2]
    exact a.2.2 t
  rw [transport,t];simp

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Rise
