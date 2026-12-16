import Rule30.QuickStopCadenceDuetEntry

/-! No later single exchange of this moving pin reaches site 3. Thirty return certificates bridge the six successful dates and the protected cone. -/
namespace Rule30.Quick.Stop.Free.Port.Cadence.Duet

open Port.Queue (Stable Safe quiet)

def waitToLock (k : Nat) := match k with
  | 6 => 29
  | 7 => 53
  | 8 => 91
  | 9 => 53
  | 10 => 89
  | 12 => 83
  | _ => 72-k

def lockIndex : Nat → Nat
  | 6 | 12 => 15
  | 7 => 9
  | 8 | 9 => 3
  | 10 => 18
  | _ => 14

set_option maxRecDepth 10000
set_option maxHeartbeats 150000000

theorem middle : ∀ i : Fin 30,
    Safe (seedAt (6+i.val)) (waitToLock (6+i.val)) (lockIndex (6+i.val)) := by
  decide +kernel

theorem capture : Neutral (run base (11*72)) := by
  have h := (init false true).path (w:=35) (k:=72) (east _ _) (by decide) (by decide +kernel)
  exact h.1.neutral (i:=⟨14,by decide⟩) h.2.1 (by decide +kernel)

theorem ignored {k : Nat} (l : 6≤k) : Stable (switched k) := by
  by_cases e : k<36
  · have u := middle ⟨k-6,by omega⟩
    dsimp only at u
    rw [Nat.add_sub_of_le l] at u
    exact quiet (entry k).1 ((entry k).2 _) u
  apply Duplex.shield silent capture (m:=k)
  intro i v
  rw [switched,flip,Rotor.Front.Pair.Compass.Queue.Flare.Copy.flip,
    if_neg (by unfold site;omega)]
  rfl

end Rule30.Quick.Stop.Free.Port.Cadence.Duet
