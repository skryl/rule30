import Rule30.PentaMatchPlate

/-! This hypothesis is the only orbit-specific residual for this
two-input receiver. The passive shield is west of the appointment,
so it also survives intervention on the live branch. -/
namespace Rule30.Penta.Match.Plate
open Rotor.Front.Pair.Compass
open Queue.Flare
open DoubleRelay.Bobbin.Track
set_option Elab.async false
set_option maxRecDepth 1024

def LockCheck : Prop := Inverter.Chain.Witness (run (row true) 97123) 2990708

theorem silent (h : LockCheck) : ¬rings (row true) := by
  exact Inverter.Chain.Witness.still (x:=raw false) (y:=raw true)
    (t:=97120) (i:=97081) (d:=3) (j:=2990708) h (by decide) (by decide)

theorem live (h : LockCheck) : ∀u,run (row true) u 2=Column.Heartbeat.high 0 u :=
  Column.Heartbeat.forever (Inverter.Chain.armed ..) (silent h)

theorem alarm (h : LockCheck) (b : Bool) :
    Column.detects (row b) ↔ Halts CTS.next CTS.halted (initial b) := by
  rw [halts]
  cases b
  · exact iff_of_true stop rfl
  exact iff_of_false (mt (Column.equivalence (Inverter.Chain.armed ..)).mp
    (silent h)) (by decide)

theorem heard (h : LockCheck) (b : Bool) (u : Nat) :
    Column.Heartbeat.breaks (row b) u ↔ b=false ∧ 6313412=u := by
  cases b
  · rw [high]
    simp
  refine iff_of_false (fun f => ?_) (by simp)
  exact silent h ((Column.Heartbeat.first_miss (Inverter.Chain.armed ..)).mp f).rings

theorem remainsLocked (h : LockCheck) : Inverter.Chain.Witness
    (run (Quiet.Beam.veto (row true) 97120 3108149) 3) 2990708 := by
  have eq (j : Int) (l : j<2990717) :
      run (Quiet.Beam.veto (row true) 97120 3108149) 3 j=run (row true) 97123 j := by
    rw [show 97123=97120+3 by decide,run_add]
    apply light_cone
    intro k a b
    rw [Quiet.Beam.veto,if_neg (by omega)]
  unfold LockCheck Inverter.Chain.Witness at h
  constructor
  · intro j l
    rw [eq j (by omega),h.1 _ l]
  rw [←h.2]
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases z : i<9
  · rw [Center.word_bit _ _ z,Center.word_bit _ _ z,eq _ (by omega)]
  have r := Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_of_not_gt z)
  rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Center.Reverse.short ..) r),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Center.Reverse.short ..) r)]

end Rule30.Penta.Match.Plate
