import Rule30.DoubleRelayBobbinTrackSingletonBound
import Rule30.DoubleRelayBobbinTrackResidues

/-! A singleton sparse FIFO needs no head phase, write cursor or tail
residue test. This applies to a correctly initialized Track computation. -/
namespace Rule30.DoubleRelay.Bobbin.Track
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false

def Singleton {q : CTS.Program} (c : CTS.Config q) :=
  ∃i,Shape.highs (iterateSource CTS.next c i).tape=1

theorem singleton_sound {P : Word} (h : P≠[]) (s : Weave.State)
    (g : Singleton (Weave.start (machine P).compile s)) :
    Weave.Stops (machine P).compile s := by
  obtain ⟨i,e⟩ := g
  apply Classical.byContradiction
  intro d
  have := Shape.live_count h s d i
  omega

theorem Approaches.single {P w : Word} (a : Approaches P w) (h : P≠[]) :
    Singleton (boundary P w) ↔ Weave.Stops (machine P).compile (false,w) := by
  refine ⟨singleton_sound h _,fun e => ?_⟩
  obtain ⟨i,g⟩ := (a e).warning (List.length_pos_iff.mpr h)
  refine ⟨i,?_⟩
  rw [g];rfl

variable {n : Nat} (p : Fin n → Two.Instr (Fin n)) (s : Two.Config (Fin n))

theorem Fixed.single :
    Singleton (CTS.initial Fixed.source (Fixed.input p s)) ↔
      Halts (Two.step p) (Two.stopped p) s :=
  ((Fixed.approaches p s).single Fixed.nonempty).trans (Fixed.correct p s)

theorem Twin.Fixed.single :
    Singleton (CTS.initial Twin.Fixed.program (Twin.Fixed.seed p s)) ↔
      Halts (Two.step p) (Two.stopped p) s :=
  ((Twin.approaches Universal.program (Universal.initial p s)).single
    Twin.Fixed.nonempty).trans (Twin.Fixed.correct p s)

end Rule30.DoubleRelay.Bobbin.Track

namespace Rule30.DoubleRelay.Bobbin.Script
open Track
set_option Elab.async false
variable {n : Nat} (p : Table n) (s : State n)

theorem single :
    Singleton (CTS.initial source (input p s)) ↔ Halts (Two.step p) (Two.stopped p) s :=
  ((approaches p s).single (List.length_pos_iff.mp (alphabet.program_pos machine))).trans
    (fixed p s)

end Rule30.DoubleRelay.Bobbin.Script
