import Rule30.DoubleRelayBobbinTrackFixed
import Rule30.DoubleRelayBobbinTrackDichotomy

/-! For the one fixed eight-appendant source, tape boundedness,
a repeated configuration, and exhaustion coincide on compiled inputs.
On the other branch every finite length bound is eventually exceeded. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Fixed
set_option Elab.async false
variable {m : Nat} (p : Fin m → Two.Instr (Fin m)) (s : Two.Config (Fin m))

def beginState := CTS.initial source (input p s)

theorem dichotomy : Dichotomy (beginState p s) (Halts (Two.step p) (Two.stopped p) s) := by
  refine ⟨correct p s,fun h => ?_⟩
  exact (Binary.unbounded Universal.program (Universal.initial p s)).mpr
    (fun e => h ((Universal.fixed p s).mp e))

theorem unbounded : Unbounded (beginState p s) ↔
    ¬Halts (Two.step p) (Two.stopped p) s := (dichotomy p s).unbounded

theorem escapes : Escapes (beginState p s) ↔
    ¬Halts (Two.step p) (Two.stopped p) s := (dichotomy p s).escapes

theorem distinct : Distinct (beginState p s) ↔
    ¬Halts (Two.step p) (Two.stopped p) s := (dichotomy p s).distinct

theorem bounded : Bounded (beginState p s) ↔
    Halts (Two.step p) (Two.stopped p) s := (dichotomy p s).bounded

theorem repeats {i j : Nat} (h : i<j) :
    iterateSource CTS.next (beginState p s) i=iterateSource CTS.next (beginState p s) j ↔
      CTS.halted (iterateSource CTS.next (beginState p s) i) := (dichotomy p s).repeats h

theorem repeated_iff :
    (∃ i j : Nat,i<j ∧ iterateSource CTS.next (beginState p s) i=
      iterateSource CTS.next (beginState p s) j) ↔ Halts (Two.step p) (Two.stopped p) s := by
  constructor
  · rintro ⟨i,j,h,e⟩
    exact (dichotomy p s).stops.mp ⟨i,(repeats p s h).mp e⟩
  intro h
  obtain ⟨i,e⟩ := eventually_fixed ((dichotomy p s).stops.mpr h)
  exact ⟨i,i+1,Nat.lt_succ_self _,e⟩

theorem prefix_live (j : Nat) (h : Binary.Live p s j) :
    ∃k,j≤k ∧ iterateSource (Two.step Universal.program) (Universal.initial p s) k=
      Universal.initial p (iterateSource (Two.step p) s j) := by
  induction j generalizing s with
  | zero => exact ⟨0,Nat.zero_le _,rfl⟩
  | succ j ih =>
    obtain ⟨d,l,a⟩ := Universal.transition p s (h 0 (Nat.succ_pos _))
    obtain ⟨k,e,b⟩ := ih (Two.step p s) (fun i v => h (i+1) (Nat.succ_lt_succ v))
    exact ⟨d+k,by omega,by rw [Two.Quotient.compose,a,b,iterateSource]⟩

theorem live (j : Nat) (h : Binary.Live p s j) :
    Binary.Live Universal.program (Universal.initial p s) j := by
  obtain ⟨k,e,b⟩ := prefix_live p s j h
  intro i u d
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le (show i≤k by omega)
  rw [Two.Quotient.compose,Two.fixed d] at b
  exact Universal.active _ _ (b ▸ d)

theorem peak (j : Nat) (h : Binary.Live p s j) :
    Peak (beginState p s) (Binary.volume Universal.program (Universal.initial p s) (2*j)) :=
  Binary.peak _ _ _ (live p s j h)

theorem delay (j : Nat) (h : Binary.Live p s j) {t : Nat}
    (stop : CTS.halted (iterateSource CTS.next (beginState p s) t)) :
    Binary.volume Universal.program (Universal.initial p s) (2*j)≤t :=
  (peak p s j h).time stop

end Rule30.DoubleRelay.Bobbin.Track.Fixed
