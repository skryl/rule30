import Rule30.DispatchBuild

/-! Compact trajectory certificates for the four motions on a 101-cell stock. -/
namespace Rule30.Rotor.Front.Pair.Compass
open Ruler

set_option maxRecDepth 12000
set_option maxHeartbeats 16000000

dispatchCutCertificate west 12276929368457721174388 2850422243373277457389260 6 11 67874500368965083586 72 41 80 41 6 11 67874500368965083586 60 16

dispatchCutCertificate east 9043 724571 0 1 0 14 10 80 10 0 1 0 60 16

dispatchCutCertificate reverseWest 191827020282640265573 835373718099228445468249 6 11 67874500368965083586 66 40 80 40 0 1 0 60 16

dispatchCutCertificate reverseEast 56536531833152996941104322127152398797455697776317646903816090737625910297358361656442999999794105301379637790231632782251608852274022466514633260907181403961230158851954447404112895188 19929924012463658518735606225401559104166963497120745825816290383963583624096958705044769795295039376018760168012693090000369440632778904030231809702653750611560650013775389108476878754188049205392471747307363569457156453796307500597535241056402012649390418348480414928076 0 1 0 616 451 80 451 6 11 67874500368965083586 60 20302236006001281049972615168016


inductive Form where
  | left | right | bare
  deriving DecidableEq

def Form.group : Form → Family
  | .left => ⟨6,11,67874500368965083586⟩
  | _ => ⟨0,1,0⟩

def Form.span : Form → Nat
  | .left => 25
  | .right => 5
  | .bare => 99

def Form.word : Form → Nat
  | .left => 20123965
  | .right => 17
  | .bare => 131771474428750652548699476437

def Form.phase : Form → Int
  | .right => 90
  | _ => 95

inductive Leg where
  | stayLeft | stayRight | turnRight | startLeft
  deriving DecidableEq

namespace Leg

def src : Leg → Form
  | stayLeft | turnRight => .left
  | stayRight => .right
  | startLeft => .bare

def dst : Leg → Form
  | stayLeft | startLeft => .left
  | stayRight | turnRight => .right

def change : Leg → Bool
  | stayLeft | stayRight => false
  | turnRight | startLeft => true

def dt : Leg → Nat
  | stayLeft => 41
  | stayRight => 10
  | turnRight => 40
  | startLeft => 451

def width : Leg → Nat
  | stayLeft => 47
  | stayRight => 9
  | turnRight => 41
  | startLeft => 517

def seed : Leg → Nat
  | stayLeft => west_word
  | stayRight => east_word
  | turnRight => reverseWest_word
  | startLeft => reverseEast_word

def drive : Leg → Nat
  | stayLeft => west_drive
  | stayRight => east_drive
  | turnRight => reverseWest_drive
  | startLeft => reverseEast_drive

def outWidth : Leg → Nat
  | turnRight => 13
  | l => l.dst.span

theorem certificate (l : Leg) : Route l.src.group l.dst.group
    (l.width+l.src.span) l.outWidth l.seed l.drive l.dt := by
  cases l
  · exact west
  · exact east
  · exact reverseWest
  · exact reverseEast

end Leg
end Rule30.Rotor.Front.Pair.Compass
