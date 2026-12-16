import Rule30.DoubleRelayBobbinTrackHeddlePaceGap

/-! The generated digit is itself a contact decision. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Heddle.Pace
set_option Elab.async false

theorem mono (v : Data) {i j : Nat} (h : i≤j) :
    turn v i+2*(j-i)≤turn v j := by
  induction j with
  | zero =>
    rw [show i=0 by omega];simp [turn]
  | succ j ih =>
    by_cases d : i≤j
    · have e := ih d
      rw [turn,gap]
      split <;> omega
    rw [show i=j+1 by omega];omega

theorem live (east : Row) (v : Data) (j : Fin 3) :
    contact (board east v) (turn v j.val+2) ↔ v j=true := by
  have a := mono v (i:=j.val) (j:=3) (by omega)
  rw [schedule east v _ (by omega)]
  constructor
  · rintro ⟨k,_,e⟩
    have l : j.val<k := by
      apply Nat.lt_of_not_ge
      intro g
      have := mono v g
      omega
    have w := mono v (show j.val+1≤k by omega)
    rw [next] at w
    cases b : v j
    · rw [b] at w
      change turn v j.val+3+_≤_ at w
      omega
    rfl
  intro b
  exact ⟨j.val+1,by omega,by rw [next,b];rfl⟩

theorem write (east : Row) (v : Data) (j : Fin 3) :
    run (board east v) (date v j.val+20) 5=v j := by
  have h := (held east v).cycle (turn v j.val+2)
  have e := (port h).trans (live east v j)
  rw [←run_add,show 11*(turn v j.val+2)+1=date v j.val+20 by unfold date;omega] at e
  exact Bool.eq_iff_iff.mpr e

/-- The one-cell intervention is performed on a generated input, at
a time that can itself depend on both earlier source bits. -/
theorem steer (east : Row) (v : Data) (j : Fin 3) (u : Bool) :
    signal (Settle.put (run (board east v) (date v j.val+20)) 5 u) 2 ↔ u=true := by
  have e := use ((held east v).cycle (turn v j.val+2)) u
  rw [←run_add,show 11*(turn v j.val+2)+1=date v j.val+20 by unfold date;omega] at e
  exact e

theorem nextDate (v : Data) (j : Fin 3) :
    date v (j.val+1)=date v j.val+(if v j then 22 else 33) := by
  rw [date,date,next,gap]
  split <;> omega

theorem admitAt (east : Row) (v : Data) (j : Fin 3) :
    signal (board east v) (date v j.val+22) ↔ v j=true := by
  rw [report (held east v),date,show (11*turn v j.val+3+22)/11=turn v j.val+2 by omega,
    live]
  exact and_iff_right (by omega)

end Rule30.DoubleRelay.Bobbin.Track.Heddle.Pace
