import Rule30.LampStopCarrier29RimEdge
import Rule30.BobbinRelayRailTwentyThreeParallelFieldCrystalPath

/-! An optional one-unit correction controlled by the running low digit. -/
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
set_option maxRecDepth 94000
set_option maxHeartbeats 660000000
set_option exponentiation.threshold 12000

namespace Adjust
open Field.Crystal (Hop film Piece)

def source := digits "0221022121212121212020212100002210221212121212120202121000"
def bridge := digits "1210000221022121212121212020212100002210221212121212120202"
def terminal := digits "0020212121212121212121202020202212120221020222121212212020"

def start (b : Bool) := (if b then digits "00012120202121212121212201220" else []) ++ pulse
def boosted (b : Bool) := digits "2020212121212121220122000012120202121212121212201220" ++ (if b then digits "00012120202121212121212201220" else []) ++
  digits "21212121212200020201221200202020122121221200121212121212020000212212122121212120122020212012221212200121200212222012220122120021220012201220121212020212122221212201220122000"
def finish (d b : Bool) := march 1 57 ++ burst (!d && b)

def amplifier : Nat := 0x1b39582f83672b05f06ce560be0d9cac17c1b39582f83883ff91cd8fc4fa39b1f89f47363f13f3c049379a3c9e12f34793c25e68f277269fdb8642e9b4f6c85d369ed90ba6e670b49440decb45a51bd968b4a37b2d10e7c5b5e0191c5e2d83238bc5b0647178b60c8e2f16c191c5e0427516400de753c501bcea78a0379d4fdee578e0014e569d8029cad3b005395c94cd53cfff5cd8c23feb9b1847fd7359b5a1569c9262141ef24c4283de498863462f58b9b70ef5f4a6e1debe94dc3bd7d29b877afa5370ef4183a98ecd19f29896c33e5312d867ca603f2c3ca17426c3b51e84d876a3d09b0ff271e9af65f0a04574be1408ae97c28126e74c2c8e27afdd65c4f5fbacb89ebf70ce61f1bced2c998d9da59331b3b4b2663676964cc6ced2c99e843d20c845c70d0508b8e1a0a1171c34bde9701bde20817d7bc4102faf788205a94b880294efbf89529df7f12a53befe2b5b3bfeb611293b56c225276ad844a4ec547324a8f76b84551eed708aa3ddae11547bb5c22a8f76b8475821b6af222cf755e4459eeabc88b3de63f028aa6ef1a6554dde34caa9bbc6990f27ebab0cc830d56199061aac3320c37a6e4b2c7a1be8158f437d02b1e86fa0530cdc71d2f44bf63a5e897ec74bd12fd8e97a25fb1d2f44bf61e8679e5a977123cb52ee24796a5dc48f4c0d34e2b6676e9c56ccedd38ad99dba5a0185cea8d08cb9d51a11973aa34232e3003d9cac17c1b39582f83672b05f07107ff239b1f89f47363f13e8e6c7e27d1cd8fc4fa39b1f89f9e0249bcd1e4f0979a3c9e12f34793b934fedc32174da7b642e9b4f6c85d373385a4a206f65a2d28decb45a51bd968873e2daf00c8e2f16c191c5e2d83238bc084ea2c8
def plate (d : Bool) : Nat := if d then
  0x304277ac2864d0f4956b4f45ab247289ac7d4f24a039a0e9e85e7b3cea6fc978d4a83bac1d0fe0df040906d13b5bbb8c5dc55df7a53e749ed04906ec6279eb61fcc7f7c663752d643b95f61d035976fb108a6a309d55a657bf96d29802fd546b690ca872b4e9d6ec3f38e221972fbd2b9635b91977a110b1110738f8c033556b824095599862fef79b3caa9c43c0c0e8333f2c0e08b3bb3d82ebbe2ad0530e3d2e2e7f3a3cf97bb5dfe252487fee5233984557d3dffbe4a68059f4ff206d15ce864d5ede1d91f1a6162a21d85b324828409b2113aaf46b3fb688c48a0b0605b98183d00dba970b7bb1c32b51fd6772745f466614b8f25b06be0b1e6a02edc2de60f06eaec2866df0d7f1fc3f7026361ac1d1415868dbfd7f4e0a9f7c74bd12fd8e97a25fb1d2f44bf61e8679e5a977123d3034d38ad99dba715b33b74e2b6676e9c56ccedd2d00c2e75468465cea8d08cb9d51a11973aa34232e3003
  else 0x304277ac2864d0f4956b4f45ab247289ac7d4f24a039a0e9e85e7b3cea6fc978d4a83bac1d0fe0df040906d13b5bbb8c5dc55df7a53e749ed04906ec6279eb61fcc7f7c663752d643b95f61d035976fb108a6a309d55a657bf96d29802fd546b690ca872b4e9d6ec3f38e221972fbd2b9635b91977a110b1110738f8c033556b824095599862fef79b3caa9c43c0c0e8333f2c0e08b3bb3d82ebbe2ad0530e3d2e2e7f3a3cf97bb5dfe252487fee5233984557d3dffbe4a68059f4ff206d15ce864d5ede1d91f1a6162a21d85b324828409b2113aaf46b3fb688c48a0b0605b98183d00dba970b7bb1c32b51fd6772745f466614b8f25b06be0b1e6a02edc2de60f06eaec2866df0d7f1fc3f7026361ac1d1415868dbfd7f4e0a9f7c74bd12fd8e97a25fb1d2f44bf61e8679e5a977123d3034d38ad99dba715b33b74e2b6676e9c56ccedd38ad99dba5a0185cea8d08cb9d51a11973aa34232e3003

theorem stitch {a b c u v z : Trace} {s t : List Hop} {w : Nat}
    (e : Field.Crystal.accepts b v s w a u=true)
    (f : Field.Crystal.accepts c z t (w >>> Field.Crystal.reach s) b v=true) :
    Field.Crystal.accepts c z (s++t) w a u=true := by
  induction s generalizing w a u with
  | nil =>
    simp only [Field.Crystal.accepts,Bool.and_eq_true,beq_iff_eq] at e
    rw [Field.Crystal.reach,Nat.shiftRight_zero] at f
    rw [List.nil_append,e.1,e.2]
    exact f
  | cons r s ih =>
    rw [Field.Crystal.accepts,Bool.and_eq_true] at e
    rw [Field.Crystal.reach,Nat.shiftRight_add] at f
    rw [List.cons_append,Field.Crystal.accepts,Bool.and_eq_true]
    exact ⟨e.1,ih e.2 f⟩

end Adjust
end Rule30.LampStop.Carrier29.Rim
