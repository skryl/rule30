import Rule30.LampStopCarrier29RimQuarterDuetBridgeFanPay

/-! A 3741-ray cell containing the two quiet pads, the Fan
gate, the charge and one final pad. Each cell returns the Q clock to its
entry phase. Its two data values use the same space. They differ by
one quiet period of active delay. -/
namespace Rule30.LampStop.Carrier29.Rim
open RingScan Carry
open Ruler (frame)
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel
open Grid.Revisit.Visit
open Quad.Pulse.Beat.Toggle (trit Shows)
open Quad.Pulse.Beat.Toggle.Meet

set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 110000000
set_option exponentiation.threshold 8192

namespace Adjust.Quarter.Duet.Bridge.Rings.Pilot.Tile

def word (b : Bool) : Nat := if b then
  0x379d4f1406f3a9e280de753c501bcea78a0379d4fdee578e0014e569d8029cad3b005395c94cd53cfff5cd8c23feb9b1847fd7359b5a1569c9262141ef24c4283de498863462f58b9b70ef5f4a6e1debe94dc3bd060ea63b3467ca625b0cf94c4b619f29896c33e5312d867ca603f2c3ca17426c3fc9c7a6bd97c28126e74c2c8e27afdd65c4f5fbacb89ebf759713d7eeb2e27afdc33987c6f3b4b267a10f48321171c34bde9701bde20817d7bc4102faf788205f5ef1040bebde20816a52e200a53befe2b5b3bfeb611293b151cc92a3ddae11547bb5c22a8f76b84551eed708aa3ddae11d6086dabc88b3dd5791167baaf222cf755e4459eeabc88b3de63f028aa6ef1a643c9faeac3320c37a6e4b2c7a1be8158f437d02b1e86fa0530cdc71d2f44bf63a5e897ec74bd12fd8e97a25fb1d2f44bf61e8679e5a977123cb52ee24796a5dc48f4c0d34e2b6676e9c56ccedd38ad99dba5a0185cea8d08cb9d51a11973aa34232e3003d9cac17c1b39582f83672b05f07107ff239b1f89f47363f13e8e6c7e27d1cd8fc4fa39b1f89f9e0249bcd1e4f0979a3c9e12f34793b934fedc32174da7b642e9b4f6c85d373385a4a206f65a2d28decb45a51bd968873e2daf00c8e2f16c191c5e2d83238bc084ea2c8
  else 0x379d4f1406f3a9e280de753c501bcea78a0379d4fdee578e0014e569d8029cad3b005395c94cd53cfff5cd8c23feb9b1847fd7359b5a1569c9262141ef24c4283de498863462f58b9b70ef5f4a6e1debe94dc3bd060ea63b3467ca625b0cf94c4b619f29896c33e5312d867ca603f2c3ca17426c3fc9c7a6bd97c28126e74c2c8e27afdd65c4f5fbacb89ebf759713d7eeb2e27afdc33987c6f3b4b267a10f48321171c34bde9701bde20817d7bc4102faf788205f5ef1040bebde20816a52e200a53befe2b5b3bfeb611293b151cc92a3ddae11547bb5c22a8f76b84551eed708aa3ddae11d6086dabc88b3dd5791167baaf222cf755e4459eeabc88b3de63f028aa6ef1a643c9faeac3320c3558664186ab0cc830de9b92cb1e86fa0530cdc71d2f44bf63a5e897ec74bd12fd8e97a25fb1d2f44bf61e8679e5a977123cb52ee24796a5dc48f4c0d34e2b6676e9c56ccedd38ad99dba5a0185cea8d08cb9d51a11973aa34232e3003d9cac17c1b39582f83672b05f07107ff239b1f89f47363f13e8e6c7e27d1cd8fc4fa39b1f89f9e0249bcd1e4f0979a3c9e12f34793b934fedc32174da7b642e9b4f6c85d373385a4a206f65a2d28decb45a51bd968873e2daf00c8e2f16c191c5e2d83238bc084ea2c8

def dawn (b : Bool) : Nat := if b then
  0x1d09b0ed47a1361da8f426c3b51e84d876a3d09b0ff271e9af65f0a04574be1408ae97c28126e74c2c8e27afdd65c4f5fbacb89ebf70ce61f1bced2c998d9da59331b3b4b267a10f48321171c341422e38682845c70d2f7a5c06f788205f5ef1040bebde20817d7bc4102faf788205a94b880294efbf8ad6ceffad844a4ec547324a8f76b84551eed708aa3ddae11547bb5c22a8f76b8475821b6af222cf798fc0a2a9bbc6990f27ebab0cc830d56199061aac3320c3558664186ab0cc830de9b92cb1e86fa0530cdc71d2f44bf61e8679e5a977123cb52ee24796a5dc48f2d4bb891e5a977123d3034d38ad99dba715b33b74e2b6676e9c56ccedd38ad99dba5a0185cea8d08cb8c00f672b05f07107ff239b1f89f47363f13e8e6c7e27e780926f34793c25e68f2784bcd1e4f0979a3c9e12f34793b934fedc32174da7b642e9b4f6c85d373385a4a206f65a2d28decb45a51bd968873e2daf00c8e2f16c191c5e2d83238bc084ea2c801bcea78a0379d4f1406f3a9fbdcaf1c0029cad3b005395a7600a72b4ec014e569d8029cae4a66a9e7ffae6c611ff5cd8c23feb9acdad0ab4e49310a0f79262141ef24c431a317ac5cdb877afa5370ef5f4a6e1de8307531d9a33e5312d867ca625b0cf94c07e587942
  else 0x1d09b0ed47a1361da8f426c3b51e84d876a3d09b0ff271e9af65f0a04574be1408ae97c28126e74c2c8e27afdd65c4f5fbacb89ebf70ce61f1bced2c998d9da59331b3b4b267a10f48321171c341422e38682845c70d2f7a5c06f788205f5ef1040bebde20817d7bc4102faf788205a94b880294efbf8ad6ceffad844a4ec547324a8f76b84551eed708aa3ddae11547bb5c22a8f76b8475821b6af222cf798fc0a2a9bbc6990f27ebab0cc830d56199061aac3320c3558664186ab0cc830de9b92cb1e86fa0530cdc71d2f44bf61e8679e5a977123cb52ee24796a5dc48f2d4bb891e5a977123d3034d38ad99dba715b33b74e2b6676e9c56ccedd38ad99dba5a0185cea8d08cb8c00f672b05f06ce560be0d9cac17c1c41ffc8e6c7e27e780926f34793c25e68f2784bcd1e4f0979a3c9e12f34793b934fedc32174da7b642e9b4f6c85d373385a4a206f65a2d28decb45a51bd968873e2daf00c8e2f16c191c5e2d83238bc084ea2c801bcea78a0379d4f1406f3a9fbdcaf1c0029cad3b005395a7600a72b4ec014e569d8029cae4a66a9e7ffae6c611ff5cd8c23feb9acdad0ab4e49310a0f79262141ef24c431a317ac5cdb877afa5370ef5f4a6e1de8307531d9a33e5312d867ca625b0cf94c07e587942

def slice (b : Bool) (i m : Nat) := (word b >>> i)%2^m
def start (b : Bool) := slice b 1430 645
def finish (b : Bool) := slice b 2075 951

theorem pass (b : Bool) : Pass (word b) 3741 0 0 := by
  cases b <;> constructor <;> decide +kernel

theorem initial (b : Bool) : Pass (dawn b) 3741 23 23 := by
  cases b <;> constructor <;> decide +kernel

theorem wake (b : Bool) : phaseAt (dawn b) 23 6%2^3741=word b := by
  cases b <;> decide +kernel

theorem placement (b : Bool) :
    slice b 0 715=Carrier29.word false 0 ∧
    slice b 715 715=Carrier29.word false 5 ∧
    slice b 3026 715=Carrier29.word false 24 := by
  cases b <;> decide +kernel

theorem frontPass (b : Bool) : Pass (start b) 645 10 15 := by
  cases b <;> constructor <;> decide +kernel

theorem rearPass (b : Bool) : Pass (finish b) 951 15 24 := by
  cases b <;> constructor <;> decide +kernel

theorem positions (b : Bool) :
    phaseAt (start b) 10 (976%29)%2^645=plate b ∧
    phaseAt (finish b) 15 (1464%29)%2^951=Pay.stock := by
  cases b <;> decide +kernel

variable {x : Row} {n i m : Nat} {b : Bool}

def Cell (x : Row) (n : Nat) (b : Bool) := Strip x n 3741 (word b)

theorem Cell.part (g : Cell x n b) (e : i+m≤3741) : Strip x (n+i) m (slice b i m) :=
  ((Strip.drop (z:=i) g (by omega)).take (z:=m) (by omega)).residue rfl

theorem Cell.pads (g : Cell x n b) :
    Packed x n 0 [false,false] ∧ Carrier29.Slot x (n+3026) false 24 := by
  have a := g.part (i:=0) (m:=715) (by decide)
  have c := g.part (i:=715) (m:=715) (by decide)
  have d := g.part (i:=3026) (m:=715) (by decide)
  rw [(placement b).1] at a
  rw [(placement b).2.1] at c
  rw [(placement b).2.2] at d
  exact ⟨⟨a,c,trivial⟩,d⟩

end Adjust.Quarter.Duet.Bridge.Rings.Pilot.Tile
end Rule30.LampStop.Carrier29.Rim
