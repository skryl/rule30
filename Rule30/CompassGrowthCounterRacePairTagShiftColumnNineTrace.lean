import Rule30.CompassGrowthCounterRacePairTagShiftColumnNineClock

/-!
Start at the 92nd update of the same encoded fields. The first
nine-bit observer starts empty on that row. Starting it three
ticks later with the second table trades three ticks of delay
for a shorter alarm. Both produce the same reports, including
every idle position and all windows that straddle an edit.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
namespace Shift
namespace Column

def warm92 (r : Nat → Row) : Signal := fun t => column r (92+t)
def earlier (w : Tape) := warm92 (run (code.row w))

variable {r : Nat → Row} {f : Signal} {t T n k i j : Nat} {w : Way}

theorem phase_92 (t : Nat) : beat (92+t)=order t := by
  unfold beat order
  repeat' split
  all_goals omega

theorem report_date (n : Nat) : 92+close n=fastStart n := by
  unfold close fastStart Scan.Early.endAt amount block;omega

theorem shift_value (r : Nat → Row) (t : Nat) (slow : Bool) :
    valueAt slow (warm92 r) t=headBit (warmed r) t := by
  rw [polarity,head_at,warm92,warmed,show 92+(t+5)=93+(t+4) by omega]

theorem shift_gate (r : Nat → Row) (t : Nat) (slow : Bool) :
    pulseAt slow (warm92 r) t=pulseAt slow (column r) (92+t) := by
  rw [pulseAt,pulseAt]
  apply congrArg (mode slow)
  apply nine_equal
  intro i _
  rw [warm92];congr 1;omega

theorem same_token (a : paired (column r) (92+t) (gate (warmed r) t)) (slow : Bool) :
    token slow (warm92 r) t=receive (warmed r) t := by
  rw [token,receive,shift_value,shift_gate,a.atMode]
  rfl

theorem correct_steady (a : Steady (column r) T w) (slow : Bool) (t : Nat) :
    token slow (warm92 r) t=receive (warmed r) t := by
  apply same_token
  rw [(along a.toSwitches).1,←phase_92]
  exact a.both _

theorem above_dry (n : Nat) : warmed (run (dry n))=signal (finite n) := by
  funext t
  rw [signal,warm_dry,line,column,←run_add];rfl

theorem above_wet (h : k≤n) : warmed (run (wet n k))=signal (extra n k) := by
  funext t
  rw [signal,warm_wet h,line,column,←run_add];rfl

theorem nine_terminates (l : t≤close n) (slow : Bool) :
    token slow (earlier (finite n)) t=expected (finite n) t := by
  have a : paired (column (run (dry n))) (92+t) (gate (warmed (run (dry n))) t) := by
    rw [above_dry]
    by_cases e : t=close n
    · rw [e,empty_gate,report_date];exact nine_end n
    rw [dry_gate (by omega),←phase_92]
    exact nine_dry (by rw [←report_date];omega)
  rw [earlier,finite_row,same_token a,above_dry,finite_trace l]

theorem nine_continues (h : k≤n) (slow : Bool) (t : Nat) :
    token slow (earlier (extra n k)) t=expected (extra n k) t := by
  rw [earlier,extra_row h,correct_steady (r:=run (wet n k)) (stable_mark h),
    above_wet h,live_trace h]

theorem nine_zero (l : j<2*block n) (slow : Bool) (t : Nat) :
    token slow (warm92 (add n j)) t=receive (zeroLine n j) t :=
  correct_steady (stable_zero l) _ _

theorem nine_one (l : i<4*block n) (slow : Bool) (t : Nat) :
    token slow (warm92 (admitRun n i)) t=receive (oneLine n i) t :=
  correct_steady (stable_one l) _ _

theorem nine_lowered (h : k≤n) (l : t≤close n) (slow : Bool) :
    token slow (warm92 (remove n k)) t=
      (if t<opening k then expected (extra n k) t else expected (finite n) t) := by
  refine (same_token ?_ slow).trans (low_trace h l)
  change paired _ _ (gate (lowLine n k) _)
  by_cases e : t=close n
  · have a := (ringing _ _).mpr (low_first h).1
    rw [e,a,report_date]
    apply paired.matching (nine_end n)
    intro i _
    rw [column,(switch h (by
      rw [←(switch_date k).2,←report_date];unfold changeTick opening close block;omega :
        issue (2*block k)≤fastStart n+i)).2]
    rfl
  rw [low_gate h (by omega),←phase_92]
  exact nine_low h (by rw [←report_date];omega)

theorem nine_raised (h : k≤n) (slow : Bool) (t : Nat) :
    token slow (warm92 (add n (block k))) t=
      (if t<opening k then expected (finite n) t else expected (extra n k) t) :=
  (nine_zero (n:=n) (j:=block k) (by unfold block;omega) slow t).trans (high_trace h t)

end Column

end Shift

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
