import Rule30.BobbinRelayRailTwinStageLatchStock
import Rule30.BobbinRelayRailTwinStageRaceGuardStock

/-! The uniform phase is actually periodic. Use two certified visits
to identify the outgoing trits, then check the fill by packed arithmetic. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Latch.Stock
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8000
open Race.Guard

theorem copy : stock=Rec.concat record 2932 stock :=
  (Stage.fixed (l:=2932) record 1).symm

theorem stable : Steady pulse pulse Stage.bits 2932 := by
  apply steady
  · obtain ⟨p,d⟩ := Stage.execute false false 1 stock
    rw [load,stock,fixed] at p d
    have q := (Stage.always false false 2).backward
    have w := (Stage.unpack (d.trans copy)).1
    have u := (At.take (a:=pulse) (b:=train pulse (Stage.rear false) 21) p.backward).1
    have v := (At.take (a:=pulse) (b:=train pulse (Stage.rear false) 43) q).1
    exact (w.sweep u).symm.trans v
  · decide +kernel

theorem locked : Repeat.unscan pulse stock=stock := by
  funext i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    rw [copy]
    unfold record
    rw [Stable.preserve stable,Rec.concat,Rec.concat]
    split
    · rfl
    exact ih _ (by omega)

theorem full : fillTrace period stock=stock := by
  have h := Repeat.packed period stock
  unfold period at *
  rwa [Stable.repeatable locked 23] at h

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Latch.Stock
