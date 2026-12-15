import Rule30.WatchHeadCanalWireUnused
import Rule30.WatchHeadCanalWireRaw
import Rule30.WatchHeadCanalWireLow
import Rule30.WatchHeadCanalWireHigh
import Rule30.WatchHeadCanalWireClock

/-! Flipping only the physical program tap when it is read is a
separate experiment. In particular, both choices of the program
fire on 01 under this intervention. Both ordinary runs are silent. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Wire

variable (n : Nat) (p a b : Bool)

/-- The raw change activates the other program exactly on active writers.
A leading zero bypasses the program. The same physical change then
causes a report just when the second input letter is high. -/
theorem rawChange :
    Watched.alarm.eventually (edit n p a b 7 37) ↔
      (if a then !p else b) = true := by
  cases p <;> cases a <;> cases b
  · simp [unusedLow]
  · exact ⟨fun _ => rfl, fun _ => ⟨_, (straySet n).1⟩⟩
  · exact ⟨fun _ => rfl, fun _ => ⟨_, (setLate n).1⟩⟩
  · exact ⟨fun _ => rfl, fun _ => ⟨_, (setEarly n).1⟩⟩
  · simp [unusedHigh]
  · exact ⟨fun _ => rfl, fun _ => ⟨_, (strayClear n).1⟩⟩
  · simp [clearLate]
  · simp [clearEarly]

/-- Both programs ignore the appendant on 01. Changing the installed
cell preserves silence, but changing its value at the read makes the
same physical detector fire. Times below start on the altered row. -/
theorem stray :
    (¬Watched.alarm.eventually (place n p false true)) ∧
    (¬Watched.alarm.eventually (flip (place n p false true) (root n+↑(37:Nat)))) ∧
    Watched.Control.First (edit n p false true 7 37)
      ((if p then 1912239 else 1912343) + 129*n) := by
  rw [(pins n p false true).1]
  cases p
  · exact ⟨quietOne n, coldOne n, straySet n⟩
  · exact ⟨coldOne n, quietOne n, strayClear n⟩

/-- The seven-tick intervention and an ordinary program exchange
are distinct physical rows even when their reports agree. -/
theorem rawChange_ne :
    edit n p a b 7 37 ≠ run (place n (!p) a b) 7 := by
  intro h
  have d := congrFun h (root n + ↑(36:Nat) + ↑(7:Nat))
  unfold edit flip trial at d
  rw [if_neg (by omega)] at d
  have i := (upper n p a b).run 7 36
  have j := (upper n (!p) a b).run 7 36
  rw [Ruler.frame] at i j
  rw [i, j] at d
  cases p <;> cases a <;> cases b <;> revert d <;> decide +kernel

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Wire
