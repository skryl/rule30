import Rule30.DoubleRelayBeaconRun
import Rule30.DoubleRelayAlternateRead
import Rule30.DoubleRelayPortFlowCompare

/-! An edit can be made on any regenerated selector. It reverses every
subsequent decision including the length of the very next payload.
Neither the command stream nor the observation rule changes. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Serial.Alternate.Beacon
open Two.Feedback Control Routing.Op Ruler
set_option Elab.async false

open Beat (trace)
open PeriodTest.Pulse

def fresh (d : Data) (b : Bool) (k : Nat) := run (input d b) (date d k)
def edited (d : Data) (b : Bool) (k : Nat) := Flow.spliceColumn (send d) b (k*turns d)

theorem generated (d : Data) (g : Good d) (b : Bool) (k : Nat) :
    Gate d (k*turns d) (fresh d b k) (pending (swap b k)) := by
  rw [←selector]
  exact (track d g b).written _

theorem sourceBit (d : Data) (g : Good d) (b : Bool) (k : Nat) :
    fresh d b k (-301)=swap b k ∧ run (fresh d b k) 5903 7=swap b k ∧
    run (flip (fresh d b k)) 5903 7=(!swap b k) ∧
    (∀ j,flip (fresh d b k) j≠fresh d b k j ↔ j= -301) ∧
    (∀ n,∀ j< -2,run (fresh d b k) (6566*n+5903) j=run (flip (fresh d b k)) (6566*n+5903) j) := by
  have a := generated d g b k
  have u := a.arrival.2.now 9 (by cases swap b k <;> decide)
  have w := a.switch.arrival.2.now 9 (by cases swap b k <;> decide)
  exact ⟨a.raw.trans (by cases swap b k <;> decide),u.trans (by cases swap b k <;> decide),
    w.trans (by cases swap b k <;> decide),one _,(continuation g a).shared (continuation g a.switch)⟩

theorem replacement (d : Data) (g : Good d) (b : Bool) (k : Nat) :
    Path d (k*turns d) (flip (fresh d b k)) (!(swap b k)) :=
  continuation g (generated d g b k).switch

theorem switched (d : Data) (b : Bool) (n : Nat) :
    lane d (!b) n=!(lane d b n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [lane,lane,ih];split <;> rfl

theorem suffix (d : Data) (b : Bool) (k n : Nat) :
    signal d b (k*turns d+n)=signal d (swap b k) n := by
  have h : lane d b (k*turns d+n)=lane d (swap b k) n := by
    induction n with
    | zero => exact cycle d b k
    | succ n ih => rw [←Nat.add_assoc,lane,lane,again,ih]
  rw [signal,result,h,again];rfl

def revised (d : Data) (b : Bool) (k i : Nat) :=
  if i<k*turns d then signal d b i else signal d (!b) i

theorem changedView (d : Data) (g : Good d) (b : Bool) (k : Nat) :
    Packets (edited d b k) (revised d b k) := by
  have e : revised d b k = fun i => if i<k*turns d then signal d b i
      else signal d (!(swap b k)) (i-k*turns d) := by
    funext i
    rw [revised]
    split
    · rfl
    rw [←show swap (!b) k=!(swap b k) by unfold swap;split <;> rfl,←suffix,
      Nat.add_sub_of_le (by omega)]
  rw [e]
  exact (track _ g _).splicePackets (replacement _ g _ _)

theorem earlier (d : Data) (b : Bool) (j k : Nat) :
    index d b j<k*turns d ↔ j<k := by
  have u := (time d (swap b j)).2.1
  unfold index
  constructor
  · intro l
    apply Decidable.byContradiction;intro v
    have h := Nat.mul_le_mul_right (turns d) (Nat.le_of_not_gt v)
    omega
  intro l
  have h := Nat.mul_le_mul_right (turns d) l
  rw [Nat.succ_mul] at h
  omega

theorem editEvents (d : Data) (g : Good d) (b : Bool) (k t : Nat) :
    complete (edited d b k) t ↔ ∃ j,t=arrival d (if j<k then b else !b) j := by
  rw [(changedView _ g _ _).view.complete]
  constructor
  · rintro ⟨n,e,u⟩
    unfold revised at u
    split at u
    · rename_i l
      obtain ⟨j,rfl⟩ := (hits _ g _ _).mp u
      exact ⟨j,by rw [if_pos ((earlier _ _ _ _).mp l)];exact e⟩
    rename_i l
    obtain ⟨j,rfl⟩ := (hits _ g _ _).mp u
    exact ⟨j,by rw [if_neg (fun h => l ((earlier _ _ _ _).mpr h))];exact e⟩
  rintro ⟨j,e⟩
  by_cases l : j<k
  · rw [if_pos l] at e
    exact ⟨index d b j,e,by rw [revised,if_pos ((earlier _ _ _ _).mpr l)];exact (hits _ g _ _).mpr ⟨j,rfl⟩⟩
  rw [if_neg l] at e
  exact ⟨index d (!b) j,e,by rw [revised,if_neg (fun h => l ((earlier _ _ _ _).mp h))];exact (hits _ g _ _).mpr ⟨j,rfl⟩⟩

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Serial.Alternate.Beacon
