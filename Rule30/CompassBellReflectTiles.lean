import Rule30.CompassBellReflectRoute
import Rule30.HiddenTileUnequal

/-!
A second detector for the same generated tag records. Write
all ordered XOR pairs of the one-bit route. Send each XOR to a
fixed packet. The length sets the threshold. No population count,
comparison or source execution is used to choose the packets.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Aperture.Digits.Reflect

open Rule30.HiddenTile.Balance (nonzero)

def routeCode : Encoding where
  left := nonzero.left
  right := nonzero.right
  start w := nonzero.start (routed (extract w))
  data w := nonzero.data (routed (extract w))

theorem signs (xs : Bits) : rank xs≠0 ↔ 2*(routed xs).count true≠(routed xs).length := by
  have t := amount xs
  rw [←difference,routing,delta,routing_size]
  rw [routing,total] at t
  omega

theorem packets {w : Bits} (h : Shape w) :
    Reaches (start w) ↔ HiddenTile.Balance.detector.eventually (routeCode.row w) := by
  rw [verdict h,signs]
  exact (HiddenTile.Balance.unequal _).symm

theorem literal (xs : Bits) :
    Reaches (start (walk xs)) ↔
      HiddenTile.Balance.detector.eventually (nonzero.row xs) := by
  rw [physical margin (shape xs),balance,HiddenTile.Balance.unequal]

theorem agrees (slack : Nat → Nat) {w : Bits} (h : Shape w) :
    Watched.alarm.eventually ((code slack).row w) ↔
      HiddenTile.Balance.detector.eventually (routeCode.row w) :=
  (physical slack h).symm.trans (packets h)

end Rule30.Rotor.Front.Pair.Compass.Bell.Aperture.Digits.Reflect
