import Rule30.CyclicScanChimeForkDate

/-! A timed intervention changes the comparison from unequal to at most. The intervention date depends only on the input size and threshold. The original evolution remains autonomous. -/
namespace Rule30.CyclicScan.Chime
open HiddenTile HiddenTile.Pace HiddenTile.Pace.Piece
open Ruler (frame)
set_option Elab.async false

open Difference (Calibrated Lower stop)
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Meter (splice)
open CyclicBank (edit)
variable {x : Row} {k t a n p : Nat} {w : List Bool}

theorem unchanged (e : Calibrated x k w) (h : w.count true<k) :
    earliest (fork x (stop k w.length)) (Balance.arrival w-1) := by
  obtain ⟨b,c⟩ := east e h
  refine ⟨(before _ (by unfold stop Balance.arrival;omega)).mpr b,?_⟩
  intro t ht
  rw [before _ (by unfold stop;unfold Balance.arrival at ht;omega)]
  exact c _ ht

theorem sameTime {y : Nat → Row} {s : Nat} (u : earliest y t) (v : earliest y s) : t=s :=
  Nat.le_antisymm (Nat.le_of_not_gt fun h => u.2 s h v.1)
    (Nat.le_of_not_gt fun h => v.2 t h u.1)

theorem changed (k : Nat) (w : List Bool) (t : Nat) :
    earliest (fork ((Difference.code k).row w) (stop k w.length)) t ↔
      (w.count true<k ∧ t=Balance.arrival w-1) ∨
      (w.count true=k ∧ t=stop k w.length+1) := by
  rw [Difference.encoded]
  have e := Difference.upper k w
  have l := Difference.lower k w
  rcases Nat.lt_trichotomy (w.count true) k with h|h|h
  · have b := unchanged e h
    constructor
    · exact fun u => .inl ⟨h,sameTime u b⟩
    intro q
    rwa [show t=Balance.arrival w-1 by omega]
  · have b := starts e l h
    constructor
    · exact fun u => .inr ⟨h,sameTime u b⟩
    intro q
    rwa [show t=stop k w.length+1 by omega]
  exact ⟨fun u => (suppressed e l h t u.1).elim,by omega⟩

theorem comparison (k : Nat) (w : List Bool) :
    (∃ t, sample (fork ((Difference.code k).row w) (stop k w.length)) t) ↔
    w.count true≤k := by
  rw [Difference.encoded]
  have e := Difference.upper k w
  have l := Difference.lower k w
  constructor
  · exact fun ⟨t,u⟩ => Nat.le_of_not_gt fun z => suppressed e l z t u
  intro u
  by_cases b : w.count true<k
  · exact ⟨_,(unchanged e b).1⟩
  exact ⟨_,(starts e l (by omega)).1⟩

open Rotor.Front.Pair.Compass.Bell.Crest.Scan.Rise (seed)

theorem alternate (w : List Bool) :
    (∃ t, sample (fork (walk.row (seed w)) (1258+15606*w.length)) t)
      ↔ 2*w.count true≤w.length := by
  rw [placed,show 1258+15606*w.length=stop w.length (Difference.twice w).length by
    unfold stop;rw [(Difference.doubled w).1];omega]
  exact (comparison w.length (Difference.twice w)).trans (by rw [(Difference.doubled w).2])

end Rule30.CyclicScan.Chime
