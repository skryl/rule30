import Rule30.BobbinRelayRailTwentyThreeParallelFieldRead

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
Three alternative final fields preserve the next carry and alter
the delay by minus one, zero, or plus one pulse according to the sum.
They all have length 292, giving 800 rays for a complete instruction.
-/

namespace Field
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

inductive Mode
  | hold | down | up
  deriving DecidableEq

def tail : Mode → List Bool
  | .hold => parse "10101011101000110"
  | .down => parse "00011101110001110"
  | .up => parse "10101110111010000"

def delay : Mode → Bool → Nat
  | .hold,_ => 16
  | .down,v => 16-v.toNat
  | .up,v => 16+v.toNat

def command (a b : Bool) (op : Mode) := first a ++ second b ++ tail op

theorem shape (a b : Bool) (op : Mode) :
    width (tail op)=292 ∧ width (command a b op)=800 := by
  cases a <;> cases b <;> cases op <;> decide +kernel

namespace Link

theorem e69 : Works (digits "12202122") (digits "200212200020202021") [false] 0 := by
  apply single
  decide +kernel

theorem e70 : Works (digits "20012202") (digits "20020") [false] 1 := by
  apply single
  decide +kernel

theorem e71 : Works (digits "2001220202") (digits "200202020") [false] 1 := by
  apply single
  decide +kernel

theorem e72 : Works (digits "20020200012201221") (digits "2021212121212121") [false] 1 := by
  apply single
  decide +kernel

theorem e73 : Works (digits "2002020002") (digits "20212122") [false] 1 := by
  apply single
  decide +kernel

theorem e74 : Works (digits "20020200020") (digits "2021212201") [false] 1 := by
  apply single
  decide +kernel

theorem e75 : Works (digits "200202001") (digits "20212121") [false] 1 := by
  apply single
  decide +kernel

theorem e76 : Works (digits "20020201222121220002") (digits "20212121220122000") [false] 1 := by
  apply single
  decide +kernel

theorem e77 : Works (digits "200212200020202021") (digits "20020201222121220002") [false] 1 := by
  apply single
  decide +kernel

theorem e78 : Works (digits "2002122001") (digits "2002020021") [false] 1 := by
  apply single
  decide +kernel

theorem e79 : Works (digits "200212212121") (digits "2002020021") [false] 1 := by
  apply single
  decide +kernel

theorem e80 : Works (digits "20021222120") (digits "200202020") [false] 1 := by
  apply single
  decide +kernel

theorem e81 : Works (digits "12202122") (digits "1222") [true] 1 := by
  apply single
  decide +kernel

theorem e82 : Works (digits "200202000") (digits "200202000") [true] 1 := by
  apply single
  decide +kernel

theorem e83 : Works (digits "20020200012121") (digits "200202000122020020") [true] 1 := by
  apply single
  decide +kernel

theorem e84 : Works (digits "2002020001220") (digits "20020200012201") [true] 1 := by
  apply single
  decide +kernel

theorem e85 : Works (digits "20020200012201") (digits "20020200012201221") [true] 1 := by
  apply single
  decide +kernel

theorem e86 : Works (digits "20020200020") (digits "20020200012121") [true] 1 := by
  apply single
  decide +kernel

theorem e87 : Works (digits "200202001") (digits "200202001") [true] 1 := by
  apply single
  decide +kernel

theorem e88 : Works (digits "2002020021") (digits "200202001") [true] 1 := by
  apply single
  decide +kernel

theorem e89 : Works (digits "20020201222") (digits "2002020001") [true] 1 := by
  apply single
  decide +kernel

theorem e90 : Works (digits "20020201222") (digits "2002020001220") [true] 1 := by
  apply single
  decide +kernel

theorem e91 : Works (digits "200202020") (digits "2002020002") [true] 1 := by
  apply single
  decide +kernel

theorem e92 : Works (digits "200202020") (digits "20020200020") [true] 1 := by
  apply single
  decide +kernel

theorem e93 : Works (digits "200212200020") (digits "20021220002") [true] 1 := by
  apply single
  decide +kernel

theorem e94 : Works (digits "200212200020") (digits "200212200020") [true] 1 := by
  apply single
  decide +kernel

theorem e95 : Works (digits "200212200020") (digits "20021220002020") [true] 1 := by
  apply single
  decide +kernel

theorem e96 : Works (digits "2002122001") (digits "2002122001") [true] 1 := by
  apply single
  decide +kernel

theorem e97 : Works (digits "20021221") (digits "200212200") [true] 1 := by
  apply single
  decide +kernel

theorem e98 : Works (digits "2002122121") (digits "2002122001") [true] 1 := by
  apply single
  decide +kernel

theorem e99 : Works (digits "202121212") (digits "20021222120") [true] 1 := by
  apply single
  decide +kernel

theorem e100 : Works (digits "2021212121212121") (digits "200212221201220202") [true] 1 := by
  apply single
  decide +kernel

theorem e101 : Works (digits "20212121220122000") (digits "200212221201220202") [true] 1 := by
  apply single
  decide +kernel

theorem e102 : Works (digits "20212122") (digits "20021221") [true] 1 := by
  apply single
  decide +kernel

theorem e103 : Works (digits "20212122") (digits "2002122121") [true] 1 := by
  apply single
  decide +kernel

theorem e104 : Works (digits "2021212201") (digits "200212212121") [true] 1 := by
  apply single
  decide +kernel

theorem e105 : Works (digits "2120121") (digits "20012202") [true] 1 := by
  apply single
  decide +kernel

theorem hold0 : Works (total 0) (register false) (tail .hold) 16 :=
  e81.follow (e6.follow (e95.follow (e28.follow
      (e51.follow (e13.follow (e64.follow (e60.follow
      (e105.follow (e70.follow (e46.follow (e10.follow
      (e35.follow (e2.follow (e94.follow (e94.follow
      (e26))))))))))))))))

theorem hold1 : Works (total 1) (register false) (tail .hold) 16 :=
  e89.follow (e11.follow (e62.follow (e80.follow
      (e91.follow (e73.follow (e102.follow (e97.follow
      (e54.follow (e23.follow (e46.follow (e10.follow
      (e35.follow (e2.follow (e94.follow (e94.follow
      (e26))))))))))))))))

theorem hold2 : Works (total 2) (register true) (tail .hold) 16 :=
  e99.follow (e80.follow (e92.follow (e74.follow
      (e104.follow (e79.follow (e88.follow (e87.follow
      (e87.follow (e75.follow (e62.follow (e34.follow
      (e19.follow (e39.follow (e44.follow (e44.follow
      (e6))))))))))))))))

theorem hold3 : Works (total 3) (register true) (tail .hold) 16 :=
  e93.follow (e24.follow (e49.follow (e11.follow
      (e62.follow (e80.follow (e52.follow (e82.follow
      (e47.follow (e11.follow (e62.follow (e34.follow
      (e19.follow (e39.follow (e44.follow (e44.follow
      (e6))))))))))))))))

theorem down0 : Works (total 0) (register false) (tail .down) 16 :=
  e69.follow (e77.follow (e76.follow (e101.follow
      (e60.follow (e105.follow (e70.follow (e45.follow
      (e45.follow (e46.follow (e10.follow (e35.follow
      (e2.follow (e94.follow (e94.follow (e94.follow
      (e26))))))))))))))))

theorem down1 : Works (total 1) (register false) (tail .down) 15 :=
  e15.follow (e35.follow (e0.follow (e54.follow
      (e54.follow (e54.follow (e23.follow (e45.follow
      (e45.follow (e46.follow (e10.follow (e35.follow
      (e2.follow (e94.follow (e94.follow (e94.follow
      (e26))))))))))))))))

theorem down2 : Works (total 2) (register true) (tail .down) 16 :=
  e38.follow (e2.follow (e26.follow (e90.follow
      (e84.follow (e85.follow (e72.follow (e100.follow
      (e60.follow (e68.follow (e9.follow (e19.follow
      (e39.follow (e44.follow (e44.follow (e44.follow
      (e6))))))))))))))))

theorem down3 : Works (total 3) (register true) (tail .down) 15 :=
  e25.follow (e14.follow (e35.follow (e42.follow
      (e44.follow (e44.follow (e5.follow (e55.follow
      (e55.follow (e55.follow (e24.follow (e14.follow
      (e35.follow (e42.follow (e44.follow (e44.follow
      (e6))))))))))))))))

theorem up0 : Works (total 0) (register false) (tail .up) 16 :=
  e81.follow (e6.follow (e94.follow (e26.follow
      (e90.follow (e84.follow (e85.follow (e72.follow
      (e100.follow (e60.follow (e105.follow (e70.follow
      (e46.follow (e10.follow (e35.follow (e2.follow
      (e26))))))))))))))))

theorem up1 : Works (total 1) (register false) (tail .up) 17 :=
  e89.follow (e11.follow (e62.follow (e80.follow
      (e92.follow (e86.follow (e83.follow (e13.follow
      (e64.follow (e60.follow (e105.follow (e70.follow
      (e46.follow (e10.follow (e35.follow (e2.follow
      (e26))))))))))))))))

theorem up2 : Works (total 2) (register true) (tail .up) 16 :=
  e99.follow (e80.follow (e91.follow (e73.follow
      (e103.follow (e98.follow (e96.follow (e78.follow
      (e88.follow (e87.follow (e87.follow (e75.follow
      (e62.follow (e34.follow (e19.follow (e39.follow
      (e6))))))))))))))))

theorem up3 : Works (total 3) (register true) (tail .up) 17 :=
  e95.follow (e28.follow (e51.follow (e13.follow
      (e64.follow (e60.follow (e68.follow (e71.follow
      (e52.follow (e82.follow (e47.follow (e11.follow
      (e62.follow (e34.follow (e19.follow (e39.follow
      (e6))))))))))))))))

end Link

theorem adjust (c a b : Bool) (op : Mode) :
    Works (total (c.toNat+a.toNat+b.toNat)) (register (Parallel.carry c a b))
      (tail op) (delay op (sum c a b)) := by
  cases op <;> cases c <;> cases a <;> cases b
  · exact Link.hold0
  · exact Link.hold1
  · exact Link.hold1
  · exact Link.hold2
  · exact Link.hold1
  · exact Link.hold2
  · exact Link.hold2
  · exact Link.hold3
  · exact Link.down0
  · exact Link.down1
  · exact Link.down1
  · exact Link.down2
  · exact Link.down1
  · exact Link.down2
  · exact Link.down2
  · exact Link.down3
  · exact Link.up0
  · exact Link.up1
  · exact Link.up1
  · exact Link.up2
  · exact Link.up1
  · exact Link.up2
  · exact Link.up2
  · exact Link.up3

theorem execute (c a b : Bool) (op : Mode) :
    Works (register c) (register (Parallel.carry c a b)) (command a b op)
      (29+delay op (sum c a b)) :=
  Works.follow (Works.follow (readFirst c a) (readSecond c a b)) (adjust c a b op)

end Field

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
