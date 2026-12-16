import Rule30.CompassGrowthCounterRacePairTagShiftEchoLapCursor

/-!
Any one edit on a data leg preserves the site-8 clock forever.
When the link is cut arbitrarily late, wait to the next aligned
protected band before transferring the invariant to the edited row.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
namespace Shift
namespace Echo
namespace Lap

def align (c t : Nat) := delay c+7+11*(t/11+1)

variable {n m c j d i u t : Nat} {v : Stream}

theorem local_edit (a : room n (m+1) c) (v : Stream) (j d : Nat)
    (l : t≤align c (22*j+1+d)+3) (q : Int) (p : q≤14) :
    edit n m c true v j d t q=run (row n m c true v) t q := by
  rw [edit,Cut.edit,Payload.Cut.broken,Guard.splice]
  split
  · rfl
  rename_i h
  conv => rhs; rw [show t=22*j+1+d+(t-(22*j+1+d)) by omega,run_add]
  apply light_cone
  intro y _ g
  unfold room at a
  unfold align delay at l
  rw [Payload.flip,Growth.replace,if_neg (by unfold Payload.port;omega)]
  rfl

theorem band (a : room n (m+1) c) (v : Stream) (t : Nat) :
    Cancel.Held (run (row n m c true v) (align c t)) 0 := by
  rw [row,align,run_add]
  have h := secure (high a v) (11*(t/11+1))
  rw [show (11*(t/11+1))%11=0 by omega] at h
  exact h

theorem local_band (a : room n (m+1) c) (v : Stream) (j d : Nat) :
    Cancel.Held (edit n m c true v j d (align c (22*j+1+d))) 0 := by
  have q := band a v (22*j+1+d)
  refine ⟨?_,?_⟩
  · intro i h
    rw [local_edit a _ _ _ (by omega) _ (by omega)]
    exact q.1 _ h
  have e : Center.Reverse.word (edit n m c true v j d (align c (22*j+1+d))) 6 9=
      Center.Reverse.word (run (row n m c true v) (align c (22*j+1+d))) 6 9 := by
    apply Center.words_equal
    intro i h
    exact local_edit a _ _ _ (by omega) _ (by omega)
  rw [e]
  exact q.2

theorem retained {z : Row} (h : Cancel.Held z 0) (u : Nat) :
    Cancel.Held (run z u) (u%11) := by
  induction u with
  | zero => exact h
  | succ u ih =>
    rw [run,show (u+1)%11=(u%11+1)%11 by omega]
    exact Cancel.Held.tick ih (by omega)

theorem onwards (n m c : Nat) (v : Stream) (j d u : Nat) :
    let s := align c (22*j+1+d)
    edit n m c true v j d (s+u)=run (edit n m c true v j d s) u := by
  dsimp only
  have h : 22*j+1+d≤align c (22*j+1+d) := by unfold align;omega
  rw [edit,Cut.edit,Payload.Cut.broken,Guard.splice,Guard.splice,if_neg (by omega),if_neg (by omega),
    show align c (22*j+1+d)+u-(22*j+1+d)=align c (22*j+1+d)-(22*j+1+d)+u by omega,run_add]

theorem insulated (a : room n (m+1) c) (v : Stream) (j d : Nat) :
    Column.column (edit n m c true v j d)=Column.line (row n m c true v) := by
  funext t
  rw [Column.line,Column.column,Column.column]
  by_cases q : t≤align c (22*j+1+d)+3
  · exact local_edit a v j d q 8 (by decide)
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (show align c (22*j+1+d)≤t by omega)
  rw [onwards,run_add,Column.final_period (retained (band a v _)) (by omega),
    Column.final_period (retained (local_band a v j d)) (by omega)]

end Lap

end Echo

end Shift

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
