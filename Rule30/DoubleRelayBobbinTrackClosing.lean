import Rule30.DoubleRelayBobbinTrackApproach
import Rule30.DoubleRelayBobbinTrackTwinSource

/-! A raw preterminal configuration characterizes the first halt,
with the same lead time for every program and input. -/
namespace Rule30.DoubleRelay.Bobbin.Track
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false

def Ends {p : CTS.Program} (x : CTS.Config p) (n : Nat) :=
  ∀k,CTS.halted (iterateSource CTS.next x k) ↔ n≤k

namespace Ends
variable {p : CTS.Program} {x y : CTS.Config p} {n m j : Nat}

theorem terminal (h : Ends x n) : Halts CTS.next CTS.halted x :=
  ⟨n,(h n).mpr (Nat.le_refl _)⟩

theorem unique (h : Ends x n) (g : Ends x m) : n=m :=
  Nat.le_antisymm ((h m).mp ((g m).mpr (Nat.le_refl _)))
    ((g n).mp ((h n).mpr (Nat.le_refl _)))

theorem advance (h : Ends x n) (e : iterateSource CTS.next x j=y) :
    Ends y (n-j) := by
  subst y
  intro k
  rw [←Code.plus,h]
  omega

theorem earlier (h : Ends y n) (e : iterateSource CTS.next x j=y) (g : 0<n) :
    Ends x (j+n) := by
  subst y
  intro k
  by_cases u : j≤k
  · rw [show k=j+(k-j) by omega,Code.plus,h]
    omega
  have a : ¬CTS.halted (iterateSource CTS.next x j) := by
    have z := h 0
    exact fun t => Nat.not_le_of_lt g (z.mp t)
  refine iff_of_false (fun d => a ?_) (by omega)
  rw [show j=k+(j-k) by omega,Code.plus]
  exact Timing.sticky d _

end Ends

theorem closing_ends {P : Word} (hP : 0<P.length) : Ends (closing P) 20 :=
  Timing.zero_first P hP true 1

theorem pulse_ends {P : Word} (hP : 0<P.length) : Ends (pulse P) 10 :=
  (closing_ends hP).advance (Timing.singleton10 P)

def Approaches (P w : Word) : Prop :=
  Weave.Stops (machine P).compile (false,w) → Drain P w

namespace Alphabet
variable {α : Type} (a : Alphabet α) (c : Controller α)

theorem approaches (ne : ∀x b,c.kind x≠.halt → c.output b x≠[])
    {w : List α} (hw : w≠[])
    (safe : ∀n,iterateSource (step c) w n≠[] → Ready c (iterateSource (step c) w n)) :
    Approaches (a.program c) (a.input c w) :=
  fun t => a.drain c ne (a.represents c hw) safe ((a.correct c ne hw safe).mp t)

end Alphabet

namespace Approaches
variable {P w : Word} (a : Approaches P w) (h : 0<P.length)
include a h

theorem twenty (j : Nat) :
    iterateSource CTS.next (boundary P w) j=closing P ↔ Ends (boundary P w) (j+20) := by
  refine ⟨fun e => (closing_ends h).earlier e (by decide),fun t => ?_⟩
  obtain ⟨k,g⟩ := (a t.terminal).last20 h
  have v := t.unique ((closing_ends h).earlier g (by decide))
  rw [show j=k by omega,g]

theorem ten (j : Nat) :
    iterateSource CTS.next (boundary P w) j=pulse P ↔ Ends (boundary P w) (j+10) := by
  refine ⟨fun e => (pulse_ends h).earlier e (by decide),fun t => ?_⟩
  obtain ⟨k,g⟩ := (a t.terminal).last10 h
  have v := t.unique ((pulse_ends h).earlier g (by decide))
  rw [show j=k by omega,g]

theorem occurs :
    (∃j,iterateSource CTS.next (boundary P w) j=pulse P) ↔
      Weave.Stops (machine P).compile (false,w) := by
  refine ⟨?_,fun t => (a t).last10 h⟩
  rintro ⟨j,e⟩
  exact ((a.ten h j).mp e).terminal

end Approaches

variable {n : Nat} (p : Fin n → Two.Instr (Fin n)) (s : Two.Config (Fin n))

theorem Binary.approaches : Approaches (Binary.payload p) (Binary.word p s) :=
  (Weave.Counter.Small.symbols n).approaches _ (Weave.Counter.Small.nonempty p)
    (Weave.Counter.Small.present s) (Weave.Counter.Small.correct p s).1

theorem Twin.approaches : Approaches (Twin.payload p) (Twin.word p s) :=
  (Twin.symbols n).approaches _ (Twin.nonempty p)
    (Twin.present s) (Twin.compact_correct p s).1

namespace Fixed

def raw := Binary.word Universal.program (Universal.initial p s)

theorem approaches : Approaches P (raw p s) :=
  Binary.approaches Universal.program (Universal.initial p s)

theorem ten (j : Nat) :
    iterateSource CTS.next (CTS.initial source (input p s)) j=pulse P ↔
      Ends (CTS.initial source (input p s)) (j+10) :=
  (approaches p s).ten (List.length_pos_iff.mpr nonempty) j

theorem occurs :
    (∃j,iterateSource CTS.next (CTS.initial source (input p s)) j=pulse P) ↔
      Halts (Two.step p) (Two.stopped p) s :=
  ((approaches p s).occurs (List.length_pos_iff.mpr nonempty)).trans (correct p s)

end Fixed
end Rule30.DoubleRelay.Bobbin.Track
