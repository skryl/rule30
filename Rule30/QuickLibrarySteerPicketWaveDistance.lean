import Rule30.QuickLibrarySteerPicketWaveCompare

namespace Rule30.Quick.Seven.Library.Steer.Picket.Wave
open Vault Packet Plan.Packed
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 2048
set_option maxRecDepth 12000

/-! One orbit supplies all the first fourteen finite tests in
Rim, including the zero-gap case. -/

variable {x : Row}

theorem shorter (h : Board x true false) (k : Nat) (l : k≤13) : Rim.crossing k := by
  let j := 13-k
  have u : j≤13 := by unfold j;omega
  have a := arrive h u
  have e : 1≤start j := by
    exact (show ∀i : Fin 14, 1≤start i.val by decide +kernel) ⟨j,by omega⟩
  have b := Rim.after a e
  rw [align] at b
  have top := arrive h (j:=13) (by decide)
  rw [show start 13=1 by decide] at top
  have d := (placed (h.initial (j:=13) (by decide))).returns top.1
  rw [align] at d
  have p := unplace d
  have r : (7*(k:Int)+2)+7*j=93 := by unfold j;omega
  refine ⟨atStation (run x (4*1)) j,?_,?_,_,b⟩
  · intro i q
    exact (p (i+7*j) (by omega)).trans (space 0 _ _ (by omega))
  rw [atStation,r,show 4*1=4 by decide,h.source]
  rfl

theorem thirteen (k : Nat) (l : k≤13) : Rim.testable k :=
  (Rim.finite_iff k).mp (shorter (loaded true false stock) k l)

end Rule30.Quick.Seven.Library.Steer.Picket.Wave
