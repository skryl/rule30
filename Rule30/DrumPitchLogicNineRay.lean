import Rule30.PacketLightRay

/-! Finite eastern data can supply an arbitrary finite stream of
raw highs. At slot j the sample (564j, 570j−1) lies on the exact
left-moving light ray to (2106j, −972j−1). Its leftmost ancestor is
6j−1. For j positive this lies beyond the two registers. -/
namespace Rule30.DrumPitch.Carry.Duplex.Socket.Logic.Radix
open Diagonal.Packets
set_option Elab.async false
set_option maxHeartbeats 2000000

def eastRay : Ray := ⟨-1,fun j => 564*j⟩

theorem sampleRay (x : Row) (j : Nat) :
    eastRay.read x j=run x (564*j) (570*(j:Int)-1) := by
  rw [Ray.read,Ground.right,Ray.edge,eastRay]
  dsimp only
  congr 1 <;> omega

theorem distance (j : Nat) :
    (570*(j:Int)-1)-(-972*(j:Int)-1)=↑(2106*j-564*j:Nat) := by omega

end Rule30.DrumPitch.Carry.Duplex.Socket.Logic.Radix
