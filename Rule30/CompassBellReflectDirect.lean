import Rule30.CompassBellReflectTiles
import Rule30.HiddenTileDifferencePacket

/-!
A single independent block per sign. Any record that the previous
two-length and pairwise encoders accept has the same marked outcome
under the linear encoder. On the walk family, each raw step goes
directly to one fixed interval without even a routing pass.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Aperture.Digits.Reflect

open Rule30.HiddenTile.Difference (nonzero detector firstAt)

def routedEncoding (e : Encoding) : Encoding where
  left := e.left
  right := e.right
  start w := e.start (routed (extract w))
  data w := e.data (routed (extract w))

theorem routedRow (e : Encoding) (w : Bits) :
    (routedEncoding e).row w=e.row (routed (extract w)) := rfl

def linear := routedEncoding nonzero

theorem direct {w : Bits} (h : Shape w) :
    Reaches (start w) ↔ detector.eventually (linear.row w) := by
  rw [linear,routedRow,verdict h,signs,HiddenTile.Difference.unequal]

theorem directWalk (xs : Bits) :
    Reaches (start (walk xs)) ↔ detector.eventually (nonzero.row xs) := by
  rw [physical margin (shape xs),balance,HiddenTile.Difference.unequal]

theorem directTime (xs : Bits) (t : Nat) :
    firstAt (nonzero.row xs) t ↔ Reaches (start (walk xs)) ∧
      t=if 2*xs.count true<xs.length then 1224+14280*xs.length+2652*xs.count true
        else 1274+15606*xs.length := by
  rw [HiddenTile.Difference.unequalReading,directWalk,HiddenTile.Difference.unequal]
  split <;> omega

end Rule30.Rotor.Front.Pair.Compass.Bell.Aperture.Digits.Reflect
