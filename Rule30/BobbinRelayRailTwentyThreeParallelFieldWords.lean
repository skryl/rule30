import Rule30.BobbinRelayRailTwentyThreeParallelFieldLinks

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
A three-part full adder. Literal records selected separately by
the two operands move the carry to the four-valued total. A fixed
last record reduces that total to the new carry.
-/

namespace Field
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

def token : Nat → Trace
  | 0 => digits "12202122"
  | 1 => digits "200212200020"
  | 2 => digits "20020201222"
  | _ => digits "202121212"

def register (c : Bool) := token (if c then 1 else 2)
def partialSum : Nat → Trace
  | 0 => token 2
  | 1 => token 3
  | _ => token 1

def total : Nat → Trace
  | 0 => token 0
  | 1 => token 2
  | 2 => token 3
  | _ => token 1

def parse (s : String) := s.toList.map (· == '1')
def first (a : Bool) := parse (if a then "001001011010000" else "001001011100000")
def second (b : Bool) := parse (if b then "01001010011000000" else "00010110101000000")
def restore := parse "0001010000"
def record (a b : Bool) := first a ++ second b ++ restore

theorem spans (a b : Bool) :
    width (first a)=240 ∧ width (second b)=268 ∧ width restore=152 ∧
      width (record a b)=660 := by
  cases a <;> cases b <;> decide +kernel

namespace Link

theorem first00 : Works (register false) (partialSum 0) (first false) 14 :=
  e15.follow
      (e35.follow (e42.follow (e7.follow (e28.follow
      (e51.follow (e13.follow (e64.follow (e60.follow
      (e68.follow (e9.follow (e19.follow (e39.follow
      (e6.follow (e26))))))))))))))

theorem first01 : Works (register false) (partialSum 1) (first true) 14 :=
  e15.follow
      (e35.follow (e42.follow (e7.follow (e27.follow
      (e50.follow (e12.follow (e63.follow (e59.follow
      (e41.follow (e57.follow (e35.follow (e2.follow
      (e26.follow (e17))))))))))))))

theorem first10 : Works (register true) (partialSum 1) (first false) 14 :=
  e26.follow
      (e16.follow (e62.follow (e34.follow (e19.follow
      (e66.follow (e21.follow (e45.follow (e45.follow
      (e46.follow (e10.follow (e35.follow (e2.follow
      (e26.follow (e17))))))))))))))

theorem first11 : Works (register true) (partialSum 2) (first true) 14 :=
  e26.follow
      (e16.follow (e62.follow (e34.follow (e20.follow
      (e67.follow (e22.follow (e52.follow (e47.follow
      (e11.follow (e62.follow (e34.follow (e19.follow
      (e39.follow (e6))))))))))))))

theorem second00 : Works (partialSum 0) (total 0) (second false) 15 :=
  e15.follow
      (e35.follow (e1.follow (e55.follow (e24.follow
      (e48.follow (e47.follow (e11.follow (e61.follow
      (e33.follow (e46.follow (e10.follow (e35.follow
      (e2.follow (e26.follow (e16.follow (e37))))))))))))))))

theorem second01 : Works (partialSum 0) (total 1) (second true) 15 :=
  e16.follow
      (e62.follow (e34.follow (e19.follow (e66.follow
      (e21.follow (e46.follow (e10.follow (e35.follow
      (e42.follow (e44.follow (e5.follow (e24.follow
      (e14.follow (e35.follow (e2.follow (e26))))))))))))))))

theorem second10 : Works (partialSum 1) (total 1) (second false) 15 :=
  e38.follow
      (e3.follow (e27.follow (e50.follow (e12.follow
      (e63.follow (e59.follow (e41.follow (e57.follow
      (e35.follow (e42.follow (e5.follow (e24.follow
      (e14.follow (e35.follow (e2.follow (e26))))))))))))))))

theorem second11 : Works (partialSum 1) (total 2) (second true) 15 :=
  e38.follow
      (e42.follow (e5.follow (e24.follow (e49.follow
      (e11.follow (e62.follow (e34.follow (e20.follow
      (e67.follow (e53.follow (e30.follow (e10.follow
      (e35.follow (e2.follow (e26.follow (e17))))))))))))))))

theorem second20 : Works (partialSum 2) (total 2) (second false) 15 :=
  e25.follow
      (e14.follow (e35.follow (e42.follow (e5.follow
      (e55.follow (e55.follow (e24.follow (e49.follow
      (e11.follow (e62.follow (e34.follow (e19.follow
      (e39.follow (e6.follow (e26.follow (e17))))))))))))))))

theorem second21 : Works (partialSum 2) (total 3) (second true) 15 :=
  e25.follow
      (e49.follow (e11.follow (e36.follow (e43.follow
      (e8.follow (e56.follow (e29.follow (e18.follow
      (e65.follow (e58.follow (e40.follow (e32.follow
      (e31.follow (e10.follow (e35.follow (e2))))))))))))))))

theorem final0 : Works (total 0) (register false) restore 8 :=
  e4.follow
      (e26.follow (e16.follow (e61.follow (e33.follow
      (e46.follow (e10.follow (e35.follow (e2.follow
      (e26)))))))))

theorem final1 : Works (total 1) (register false) restore 8 :=
  e15.follow
      (e35.follow (e0.follow (e54.follow (e23.follow
      (e46.follow (e10.follow (e35.follow (e2.follow
      (e26)))))))))

theorem final2 : Works (total 2) (register true) restore 8 :=
  e38.follow
      (e1.follow (e24.follow (e49.follow (e11.follow
      (e62.follow (e34.follow (e19.follow (e39.follow
      (e6)))))))))

theorem final3 : Works (total 3) (register true) restore 8 :=
  e25.follow
      (e14.follow (e35.follow (e42.follow (e5.follow
      (e55.follow (e24.follow (e14.follow (e35.follow
      (e2)))))))))

end Link

theorem readFirst (c a : Bool) :
    Works (register c) (partialSum (c.toNat+a.toNat)) (first a) 14 := by
  cases c <;> cases a
  · exact Link.first00
  · exact Link.first01
  · exact Link.first10
  · exact Link.first11

theorem readSecond (c a b : Bool) :
    Works (partialSum (c.toNat+a.toNat)) (total (c.toNat+a.toNat+b.toNat)) (second b) 15 := by
  cases c <;> cases a <;> cases b
  · exact Link.second00
  · exact Link.second01
  · exact Link.second10
  · exact Link.second11
  · exact Link.second10
  · exact Link.second11
  · exact Link.second20
  · exact Link.second21

theorem finish (c a b : Bool) :
    Works (total (c.toNat+a.toNat+b.toNat)) (register (Parallel.carry c a b)) restore 8 := by
  cases c <;> cases a <;> cases b
  · exact Link.final0
  · exact Link.final1
  · exact Link.final1
  · exact Link.final2
  · exact Link.final1
  · exact Link.final2
  · exact Link.final2
  · exact Link.final3

theorem advance (c a b : Bool) :
    Works (register c) (register (Parallel.carry c a b)) (record a b) 37 :=
  Works.follow (Works.follow (readFirst c a) (readSecond c a b)) (finish c a b)

end Field

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
