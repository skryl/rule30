import Rule30.DoubleRelayBobbinTrackEscape
import Rule30.DoubleRelayBobbinTrackBinaryDelay

/-! Every compiled computation has exactly two possibilities. It stops
with an empty tape, or every bounded tape size is left behind. Even
in the first case, no nonempty configuration occurs twice. -/
namespace Rule30.DoubleRelay.Bobbin.Track
set_option Elab.async false

variable {p : CTS.Program} {x : CTS.Config p}

def Bounded (x : CTS.Config p) :=
  ∃b,∀k,(iterateSource CTS.next x k).tape.length≤b

theorem halt_later {n t : Nat} (h : CTS.halted (iterateSource CTS.next x n)) (l : n≤t) :
    CTS.halted (iterateSource CTS.next x t) := by
  have a := remaining x h t
  rw [Nat.sub_eq_zero_of_le l] at a
  exact List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero a)

theorem repeated_empty {i j : Nat} (l : i<j)
    (r : iterateSource CTS.next x i=iterateSource CTS.next x j)
    (h : Halts CTS.next CTS.halted x) : CTS.halted (iterateSource CTS.next x i) := by
  obtain ⟨n,h⟩ := h
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases g : n≤j
    · rw [r]
      exact halt_later h g
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_ge g)
    rw [Code.plus,←r,←Code.plus] at h
    exact ih _ (by omega) h

theorem eventually_fixed (h : Halts CTS.next CTS.halted x) :
    ∃i,iterateSource CTS.next x i=iterateSource CTS.next x (i+1) := by
  obtain ⟨n,h⟩ := h
  refine ⟨n,?_⟩
  rw [iter_next,CTS.next,show (iterateSource CTS.next x n).tape=[] from h]

theorem Bounded.not_unbounded (g : Bounded x) : ¬Unbounded x := by
  obtain ⟨b,g⟩ := g
  intro h
  obtain ⟨t,l⟩ := h (b+1)
  exact Nat.not_succ_le_self _ (Nat.le_trans l (g t))

theorem bounded_of_halt (h : Halts CTS.next CTS.halted x) : Bounded x := by
  obtain ⟨n,g⟩ := h
  exact ⟨n,fun k => Nat.le_trans (remaining x g k) (Nat.sub_le _ _)⟩

structure Dichotomy (x : CTS.Config p) (halts : Prop) : Prop where
  stops : Halts CTS.next CTS.halted x ↔ halts
  grows : ¬halts → Unbounded x

namespace Dichotomy
variable {halts : Prop} (d : Dichotomy x halts)
include d

theorem unbounded : Unbounded x ↔ ¬halts :=
  ⟨fun h e => h.infinite (d.stops.mpr e), d.grows⟩

theorem escapes : Escapes x ↔ ¬halts := escape_iff.trans d.unbounded

theorem distinct : Distinct x ↔ ¬halts := distinct_iff.trans d.unbounded

theorem bounded : Bounded x ↔ halts :=
  ⟨fun h => Classical.byContradiction (fun e => h.not_unbounded (d.grows e)),
    fun h => bounded_of_halt (d.stops.mpr h)⟩

theorem repeats {i j : Nat} (h : i<j) :
    iterateSource CTS.next x i=iterateSource CTS.next x j ↔
      CTS.halted (iterateSource CTS.next x i) := by
  constructor
  · intro r
    have b : Bounded x := bounded_of_repeat h r
    exact repeated_empty h r (d.stops.mpr (d.bounded.mp b))
  intro e
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt h)
  rw [Code.plus]
  clear h
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [iter_next,←ih,CTS.next,show (iterateSource CTS.next x i).tape=[] from e]

end Dichotomy

namespace Binary
variable {n : Nat} (p : Weave.Counter.Program (Fin n)) (s : Two.Config (Fin n))

theorem dichotomy : Dichotomy (CTS.initial (source p) (input p s))
    (Halts (Two.step p) (Two.stopped p) s) := by
  refine ⟨correct p s,?_⟩
  intro h
  obtain ⟨safe,g⟩ := Weave.Counter.Small.correct p s
  exact (Weave.Counter.Small.symbols n).unbounded _ (Weave.Counter.Small.nonempty p)
    safe (fun v => h (g.mp v))

theorem unbounded : Unbounded (CTS.initial (source p) (input p s)) ↔
    ¬Halts (Two.step p) (Two.stopped p) s := (dichotomy p s).unbounded

theorem escapes : Escapes (CTS.initial (source p) (input p s)) ↔
    ¬Halts (Two.step p) (Two.stopped p) s := (dichotomy p s).escapes

theorem distinct : Distinct (CTS.initial (source p) (input p s)) ↔
    ¬Halts (Two.step p) (Two.stopped p) s := (dichotomy p s).distinct

theorem bounded : Bounded (CTS.initial (source p) (input p s)) ↔
    Halts (Two.step p) (Two.stopped p) s := (dichotomy p s).bounded

end Binary
end Rule30.DoubleRelay.Bobbin.Track
