import Rule30.HiddenTileHollyApexSextetRun

/-! A stationary phase decoder. All matches after the first are
20,569 ticks apart. Ten high probes suffice even during startup. -/
namespace Rule30.TagRelay.Apex.Bank.Sextet
open HiddenTile.Holly.Home.Sixteen (Nibble Ready)
set_option maxRecDepth 6000

def alarm (x : Row) := Beacon.Long.test 10 false x

theorem fits (k : Nat) : Beacon.Long.Fits 10 (program k) := by
  intro x y i g
  change Ready x (Bridge.drive cycleCmd y) i at g
  change Beacon.Long.Frame 10 x period i
  rw [Bridge.drive,Cross.issue,(by rfl : Bridge.gap cycleCmd=1609)] at g
  exact Beacon.Long.standard g (by decide) (by decide) (by decide) (by decide)

theorem clock (k : Nat) : Stream.clock program k=period*k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Stream.clock,ih,Nat.mul_succ];rfl

theorem circulating (v : Six) (k : Nat) : state v k=5 ↔ marked v=true := by
  induction k with
  | zero =>
    change Lift.arrive (arrive v)=5 ↔ marked v=true
    rw [arrive]
    cases marked v <;> decide
  | succ k ih =>
    change Bridge.station cycleCmd (state v k)=5 ↔ marked v=true
    rw [(by decide +kernel : ∀i : Nibble,Bridge.station cycleCmd i=5 ↔ i=5),ih]

theorem visit (r : Row) (v : Six) (k : Nat) :
    Ready (run (board r v) (arrival k)) (Stream.tape program k) (state v k) := by
  have h := Stream.resume (enters r v) k
  rw [clock,←run_add] at h
  exact h

theorem observed (r : Row) (v : Six) (k : Nat) :
    run (board r v) (arrival k+2115) sensor=run (board r v) 679 472 := by
  have z := Beacon.Long.frame (enters r v) fits k
  rw [clock,←run_add] at z
  obtain ⟨d,h,_,_,p⟩ := z
  rw [arrival,run_add,p _ (by unfold Beacon.Long.length at h;omega),
    (ready r v).1]
  apply Bool.eq_iff_iff.mpr
  rw [(by decide +kernel : ∀i : Nibble,Fixed.tone i 2115=true ↔ i=5)]
  exact circulating v k

theorem rolling (r : Row) (v : Six) (t : Nat) :
    alarm (board r v) t ↔
      (∃k,t=arrival k+2109) ∧ run (board r v) 679 472=true := by
  by_cases a : start≤t
  · obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le a
    rw [alarm,Beacon.Long.shift,Beacon.Long.stream (enters r v) fits,
      (ready r v).1,←exists_and_right]
    apply exists_congr
    intro k
    rw [clock,arrival,Nat.add_assoc,Nat.add_left_cancel_iff]
    exact and_congr_right (fun _ => circulating v k)
  apply iff_of_false
  · intro h
    have z := (Beacon.Long.frame (enters r v) fits 0).blank
    rw [clock,Nat.mul_zero,run] at z
    exact Beacon.Long.gap h (Nat.lt_of_not_le a) (by unfold start;omega) z
  rintro ⟨⟨k,e⟩,_⟩
  unfold arrival at e
  omega

theorem repeated (r : Row) (v : Six) (cutoff : Nat) :
    (∃t,cutoff≤t ∧ alarm (board r v) t) ↔ ∃i,atPop v i=[] := by
  rw [←early r v]
  constructor
  · rintro ⟨t,_,h⟩
    exact ((rolling _ _ _).mp h).2
  intro e
  exact ⟨arrival cutoff+2109,by unfold arrival period;omega,
    (rolling _ _ _).mpr ⟨⟨_,rfl⟩,e⟩⟩

end Rule30.TagRelay.Apex.Bank.Sextet
