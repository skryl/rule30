import Rule30.QuickStopBinaryReject

/-! On five separate diagnostic runs every parse is lost
at the original marked tick. The same runs preserve the
site-3 oscillator and suppress the spatial report forever. -/
namespace Rule30.Quick.Stop.Free.Port.Pairs

private theorem enough {s : Tape} {q r : Nat}
    (g : 16≤(clock s).E) (l : r<q+(4+q+3)) :
    r<q+(Rotor.Front.Pair.Compass.Queue.Binary.capacity (clock s) 2 q+3) := by
  have p : 4≤(clock s).E.log2 := (Nat.le_log2 (by omega)).mpr g
  unfold Rotor.Front.Pair.Compass.Queue.Binary.capacity
  omega

set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

theorem first_reject : Reject early 21 157 29 ∧ Reject early 157 157 27 := by
  constructor
  · refine deny 13 4 28 0 29 27 ?_ ?_ ?_ ?_ ?_ ?_ (enough (by decide) (by decide)) first_denied.1
    all_goals decide +kernel
  refine deny 61 5 26 0 27 24 ?_ ?_ ?_ ?_ ?_ ?_ (enough (by decide) (by decide)) first_denied.2
  all_goals decide +kernel

theorem second_reject : Reject later 3 169 32 ∧ Reject later 169 169 27 := by
  constructor
  · refine deny 173 10 16 2 17 15 ?_ ?_ ?_ ?_ ?_ ?_ (enough (by decide) (by decide)) second_denied.1
    all_goals decide +kernel
  refine deny 9 5 25 0 27 24 ?_ ?_ ?_ ?_ ?_ ?_ (enough (by decide) (by decide)) second_denied.2
  all_goals decide +kernel

theorem direct_reject : Reject direct 45 45 27 := by
  refine deny 13 5 25 0 27 23 ?_ ?_ ?_ ?_ ?_ ?_ (enough (by decide) (by decide)) direct_denied
  all_goals decide +kernel

end Rule30.Quick.Stop.Free.Port.Pairs
