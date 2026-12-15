import Rule30.QuickIslandsRingTable

/-! Trace and alarm certificate for arbitrarily many repeats.
No restriction is placed on the word above the initial register. -/
namespace Rule30.Quick.Islands.Ring
open Seven.Mixer (Good)

theorem small (t : Nat) : offset t<46 := by unfold offset;split <;> omega

theorem succ (t : Nat) : offset (t+1)=offset (offset t+1) := by
  unfold offset
  repeat' split
  all_goals omega

theorem command (t : Nat) : drive (offset t)=drive t := by
  by_cases h : t<29
  · rw [offset,if_pos h]
  rw [drive,if_neg (by unfold offset;split <;> omega),drive,if_neg (by omega)]
  unfold period
  rw [show (offset t-22)%17=(t-22)%17 by unfold offset;split <;> omega]

theorem reduced (t : Nat) : signal (offset t) ↔ signal t := by
  unfold signal offset
  split <;> omega

variable {v : Bool} {x : Nat}

theorem routes (v : Bool) (t : Nat) :
    Pass (drive t) (states v (offset t)) (states v (offset (t+1))) (edges v (offset t)) := by
  have h := checked v ⟨_,small t⟩
  dsimp only at h
  rw [command,←succ] at h
  exact h

theorem holds (h : Good v x) (t : Nat) :
    (states v (offset t)).Holds (Decade.word x drive t) := by
  induction t with
  | zero => cases v <;> exact h
  | succ t ih => exact (advance ih (routes _ _)).2

theorem accepts (h : Good v x) (t : Nat) :
    Decade.Matches (drive t) (Decade.word x drive t) :=
  (advance (holds h t) (routes _ _)).1

theorem read (h : Good v x) (t : Nat) (i : Nat) (l : i<5) :
    (Decade.word x drive t).testBit i=(trace v i).testBit (offset t) := by
  obtain ⟨j,e⟩ := holds h t
  have a := (routes v t).1
  rw [Agree.truncate _ (states v (offset t)).width i (by omega),e]
  exact columns v ⟨_,small t⟩ j ⟨i,l⟩

theorem bridge_columns (h : Good v x) (t : Nat) :
    (Decade.word x drive t).testBit 0=(trace v 0).testBit (offset t) ∧
    (Decade.word x drive t).testBit 1=(trace v 1).testBit (offset t) :=
  ⟨read h _ _ (by decide),read h _ _ (by decide)⟩

theorem pattern (h : Good v x) (t : Nat) :
    Decade.word x drive t%32=16 ↔ v=true ∧ signal t := by
  obtain ⟨j,e⟩ := holds h t
  have a := (routes v t).1
  have b : 32∣2^(states v (offset t)).width := Nat.pow_dvd_pow (2:Nat) a
  rw [←Nat.mod_mod_of_dvd _ b,e,←reduced t]
  exact alarm v ⟨_,small t⟩ j

end Rule30.Quick.Islands.Ring
