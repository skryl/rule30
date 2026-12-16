import Rule30.DoubleRelayBobbinTrackRetrySignal
import Rule30.DoubleRelayBobbinTrackFixed

/-! The program and all calibration data are common to the entire
two-counter source family. The schedule can be chosen after encoding. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Fixed
open Rotor.Front.Pair.Compass
set_option Elab.async false

def ping (s : Retry.Schedule) := Retry.pulse s 8 (Queue.data source).length

variable {m : Nat} (p : Fin m → Two.Instr (Fin m)) (z : Two.Config (Fin m))
    (s : Retry.Schedule)
local notation "X" => Encoding.row encoding (input p z)

theorem permanent :
    (∃i,∀n,i≤n → ∀k,ping s X n k) ↔ Halts (Two.step p) (Two.stopped p) z :=
  (Retry.permanent s source (input p z)).trans (correct p z)

theorem cofinal (service : Nat → Prop) (live : ∀i,∃n,i≤n ∧ service n)
    (rounds : Nat → Nat) (cut : Nat) :
    (∃n,cut≤n ∧ service n ∧ ping s X n (rounds n)) ↔
      Halts (Two.step p) (Two.stopped p) z :=
  (Retry.cofinal s source (input p z) service live rounds cut).trans (correct p z)

theorem silent :
    (∀n k,¬ping s X n k) ↔ ¬Halts (Two.step p) (Two.stopped p) z := by
  constructor
  · intro h g
    obtain ⟨i,v⟩ := (permanent p z s).mpr g
    exact h i 0 (v i (Nat.le_refl _) 0)
  intro h n k e
  exact h ((correct p z).mp ⟨n,(Retry.signal s source _ n k).mp e⟩)

end Rule30.DoubleRelay.Bobbin.Track.Fixed
