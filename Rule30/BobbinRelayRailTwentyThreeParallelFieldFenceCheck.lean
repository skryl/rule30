import Rule30.BobbinRelayRailTwentyThreeParallelFieldFenceGuard

/-!
The actual paths through the two operand fields and the last
operation. The bound at entry to each part is in units of
27 rays minus 40 ticks. A decrement on a one sum requires
one full pulse of credit. No restriction on the pulse count
is imposed for the other paths.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

namespace Field.Fence
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x y s : Tape} {n i j k t r l m h : Nat} {u v z : Trace} {w p : List Bool} {a b c : Bool}

theorem first00 : Guard (register false) (partialSum 0) (first false) 14 (0) := by
  have h := (guard (q:=0) Link.e15 (by decide +kernel)).follow
    ((guard (q:=-102) Link.e35 (by decide +kernel)).follow
    ((guard (q:=-204) Link.e42 (by decide +kernel)).follow
    ((guard (q:=-144) Link.e7 (by decide +kernel)).follow
    ((guard (q:=234) Link.e28 (by decide +kernel)).follow
    ((guard (q:=132) Link.e51 (by decide +kernel)).follow
    ((guard (q:=192) Link.e13 (by decide +kernel)).follow
    ((guard (q:=90) Link.e64 (by decide +kernel)).follow
    ((guard (q:=150) Link.e60 (by decide +kernel)).follow
    ((guard (q:=-270) Link.e68 (by decide +kernel)).follow
    ((guard (q:=-210) Link.e9 (by decide +kernel)).follow
    ((guard (q:=-312) Link.e19 (by decide +kernel)).follow
    ((guard (q:=-414) Link.e39 (by decide +kernel)).follow
    ((guard (q:=-516) Link.e6 (by decide +kernel)).follow
    ((guard (q:=-138) Link.e26 (by decide +kernel))))))))))))))))
  exact h

theorem first01 : Guard (register false) (partialSum 1) (first true) 14 (0) := by
  have h := (guard (q:=0) Link.e15 (by decide +kernel)).follow
    ((guard (q:=-102) Link.e35 (by decide +kernel)).follow
    ((guard (q:=-204) Link.e42 (by decide +kernel)).follow
    ((guard (q:=-144) Link.e7 (by decide +kernel)).follow
    ((guard (q:=234) Link.e27 (by decide +kernel)).follow
    ((guard (q:=132) Link.e50 (by decide +kernel)).follow
    ((guard (q:=192) Link.e12 (by decide +kernel)).follow
    ((guard (q:=90) Link.e63 (by decide +kernel)).follow
    ((guard (q:=150) Link.e59 (by decide +kernel)).follow
    ((guard (q:=-270) Link.e41 (by decide +kernel)).follow
    ((guard (q:=108) Link.e57 (by decide +kernel)).follow
    ((guard (q:=-312) Link.e35 (by decide +kernel)).follow
    ((guard (q:=-414) Link.e2 (by decide +kernel)).follow
    ((guard (q:=-36) Link.e26 (by decide +kernel)).follow
    ((guard (q:=-138) Link.e17 (by decide +kernel))))))))))))))))
  exact h

theorem first10 : Guard (register true) (partialSum 1) (first false) 14 (0) := by
  have h := (guard (q:=0) Link.e26 (by decide +kernel)).follow
    ((guard (q:=-102) Link.e16 (by decide +kernel)).follow
    ((guard (q:=-204) Link.e62 (by decide +kernel)).follow
    ((guard (q:=-144) Link.e34 (by decide +kernel)).follow
    ((guard (q:=-246) Link.e19 (by decide +kernel)).follow
    ((guard (q:=-348) Link.e66 (by decide +kernel)).follow
    ((guard (q:=-288) Link.e21 (by decide +kernel)).follow
    ((guard (q:=-390) Link.e45 (by decide +kernel)).follow
    ((guard (q:=-330) Link.e45 (by decide +kernel)).follow
    ((guard (q:=-270) Link.e46 (by decide +kernel)).follow
    ((guard (q:=-210) Link.e10 (by decide +kernel)).follow
    ((guard (q:=-312) Link.e35 (by decide +kernel)).follow
    ((guard (q:=-414) Link.e2 (by decide +kernel)).follow
    ((guard (q:=-36) Link.e26 (by decide +kernel)).follow
    ((guard (q:=-138) Link.e17 (by decide +kernel))))))))))))))))
  exact h

theorem first11 : Guard (register true) (partialSum 2) (first true) 14 (0) := by
  have h := (guard (q:=0) Link.e26 (by decide +kernel)).follow
    ((guard (q:=-102) Link.e16 (by decide +kernel)).follow
    ((guard (q:=-204) Link.e62 (by decide +kernel)).follow
    ((guard (q:=-144) Link.e34 (by decide +kernel)).follow
    ((guard (q:=-246) Link.e20 (by decide +kernel)).follow
    ((guard (q:=-348) Link.e67 (by decide +kernel)).follow
    ((guard (q:=-288) Link.e22 (by decide +kernel)).follow
    ((guard (q:=-390) Link.e52 (by decide +kernel)).follow
    ((guard (q:=-330) Link.e47 (by decide +kernel)).follow
    ((guard (q:=-270) Link.e11 (by decide +kernel)).follow
    ((guard (q:=-372) Link.e62 (by decide +kernel)).follow
    ((guard (q:=-312) Link.e34 (by decide +kernel)).follow
    ((guard (q:=-414) Link.e19 (by decide +kernel)).follow
    ((guard (q:=-516) Link.e39 (by decide +kernel)).follow
    ((guard (q:=-618) Link.e6 (by decide +kernel))))))))))))))))
  exact h

theorem second00 : Guard (partialSum 0) (total 0) (second false) 15 (-240) := by
  have h := (guard (q:=-240) Link.e15 (by decide +kernel)).follow
    ((guard (q:=-342) Link.e35 (by decide +kernel)).follow
    ((guard (q:=-444) Link.e1 (by decide +kernel)).follow
    ((guard (q:=-66) Link.e55 (by decide +kernel)).follow
    ((guard (q:=-6) Link.e24 (by decide +kernel)).follow
    ((guard (q:=-108) Link.e48 (by decide +kernel)).follow
    ((guard (q:=-48) Link.e47 (by decide +kernel)).follow
    ((guard (q:=12) Link.e11 (by decide +kernel)).follow
    ((guard (q:=-90) Link.e61 (by decide +kernel)).follow
    ((guard (q:=-30) Link.e33 (by decide +kernel)).follow
    ((guard (q:=-132) Link.e46 (by decide +kernel)).follow
    ((guard (q:=-72) Link.e10 (by decide +kernel)).follow
    ((guard (q:=-174) Link.e35 (by decide +kernel)).follow
    ((guard (q:=-276) Link.e2 (by decide +kernel)).follow
    ((guard (q:=102) Link.e26 (by decide +kernel)).follow
    ((guard (q:=0) Link.e16 (by decide +kernel)).follow
    ((guard (q:=-102) Link.e37 (by decide +kernel))))))))))))))))))
  exact h

theorem second01 : Guard (partialSum 0) (total 1) (second true) 15 (-240) := by
  have h := (guard (q:=-240) Link.e16 (by decide +kernel)).follow
    ((guard (q:=-342) Link.e62 (by decide +kernel)).follow
    ((guard (q:=-282) Link.e34 (by decide +kernel)).follow
    ((guard (q:=-384) Link.e19 (by decide +kernel)).follow
    ((guard (q:=-486) Link.e66 (by decide +kernel)).follow
    ((guard (q:=-426) Link.e21 (by decide +kernel)).follow
    ((guard (q:=-528) Link.e46 (by decide +kernel)).follow
    ((guard (q:=-468) Link.e10 (by decide +kernel)).follow
    ((guard (q:=-570) Link.e35 (by decide +kernel)).follow
    ((guard (q:=-672) Link.e42 (by decide +kernel)).follow
    ((guard (q:=-612) Link.e44 (by decide +kernel)).follow
    ((guard (q:=-552) Link.e5 (by decide +kernel)).follow
    ((guard (q:=-174) Link.e24 (by decide +kernel)).follow
    ((guard (q:=-276) Link.e14 (by decide +kernel)).follow
    ((guard (q:=-378) Link.e35 (by decide +kernel)).follow
    ((guard (q:=-480) Link.e2 (by decide +kernel)).follow
    ((guard (q:=-102) Link.e26 (by decide +kernel))))))))))))))))))
  exact h

theorem second10 : Guard (partialSum 1) (total 1) (second false) 15 (-240) := by
  have h := (guard (q:=-240) Link.e38 (by decide +kernel)).follow
    ((guard (q:=-342) Link.e3 (by decide +kernel)).follow
    ((guard (q:=36) Link.e27 (by decide +kernel)).follow
    ((guard (q:=-66) Link.e50 (by decide +kernel)).follow
    ((guard (q:=-6) Link.e12 (by decide +kernel)).follow
    ((guard (q:=-108) Link.e63 (by decide +kernel)).follow
    ((guard (q:=-48) Link.e59 (by decide +kernel)).follow
    ((guard (q:=-468) Link.e41 (by decide +kernel)).follow
    ((guard (q:=-90) Link.e57 (by decide +kernel)).follow
    ((guard (q:=-510) Link.e35 (by decide +kernel)).follow
    ((guard (q:=-612) Link.e42 (by decide +kernel)).follow
    ((guard (q:=-552) Link.e5 (by decide +kernel)).follow
    ((guard (q:=-174) Link.e24 (by decide +kernel)).follow
    ((guard (q:=-276) Link.e14 (by decide +kernel)).follow
    ((guard (q:=-378) Link.e35 (by decide +kernel)).follow
    ((guard (q:=-480) Link.e2 (by decide +kernel)).follow
    ((guard (q:=-102) Link.e26 (by decide +kernel))))))))))))))))))
  exact h

theorem second11 : Guard (partialSum 1) (total 2) (second true) 15 (-240) := by
  have h := (guard (q:=-240) Link.e38 (by decide +kernel)).follow
    ((guard (q:=-342) Link.e42 (by decide +kernel)).follow
    ((guard (q:=-282) Link.e5 (by decide +kernel)).follow
    ((guard (q:=96) Link.e24 (by decide +kernel)).follow
    ((guard (q:=-6) Link.e49 (by decide +kernel)).follow
    ((guard (q:=54) Link.e11 (by decide +kernel)).follow
    ((guard (q:=-48) Link.e62 (by decide +kernel)).follow
    ((guard (q:=12) Link.e34 (by decide +kernel)).follow
    ((guard (q:=-90) Link.e20 (by decide +kernel)).follow
    ((guard (q:=-192) Link.e67 (by decide +kernel)).follow
    ((guard (q:=-132) Link.e53 (by decide +kernel)).follow
    ((guard (q:=-72) Link.e30 (by decide +kernel)).follow
    ((guard (q:=-174) Link.e10 (by decide +kernel)).follow
    ((guard (q:=-276) Link.e35 (by decide +kernel)).follow
    ((guard (q:=-378) Link.e2 (by decide +kernel)).follow
    ((guard (q:=0) Link.e26 (by decide +kernel)).follow
    ((guard (q:=-102) Link.e17 (by decide +kernel))))))))))))))))))
  exact h

theorem second20 : Guard (partialSum 2) (total 2) (second false) 15 (-240) := by
  have h := (guard (q:=-240) Link.e25 (by decide +kernel)).follow
    ((guard (q:=-342) Link.e14 (by decide +kernel)).follow
    ((guard (q:=-444) Link.e35 (by decide +kernel)).follow
    ((guard (q:=-546) Link.e42 (by decide +kernel)).follow
    ((guard (q:=-486) Link.e5 (by decide +kernel)).follow
    ((guard (q:=-108) Link.e55 (by decide +kernel)).follow
    ((guard (q:=-48) Link.e55 (by decide +kernel)).follow
    ((guard (q:=12) Link.e24 (by decide +kernel)).follow
    ((guard (q:=-90) Link.e49 (by decide +kernel)).follow
    ((guard (q:=-30) Link.e11 (by decide +kernel)).follow
    ((guard (q:=-132) Link.e62 (by decide +kernel)).follow
    ((guard (q:=-72) Link.e34 (by decide +kernel)).follow
    ((guard (q:=-174) Link.e19 (by decide +kernel)).follow
    ((guard (q:=-276) Link.e39 (by decide +kernel)).follow
    ((guard (q:=-378) Link.e6 (by decide +kernel)).follow
    ((guard (q:=0) Link.e26 (by decide +kernel)).follow
    ((guard (q:=-102) Link.e17 (by decide +kernel))))))))))))))))))
  exact h

theorem second21 : Guard (partialSum 2) (total 3) (second true) 15 (-240) := by
  have h := (guard (q:=-240) Link.e25 (by decide +kernel)).follow
    ((guard (q:=-342) Link.e49 (by decide +kernel)).follow
    ((guard (q:=-282) Link.e11 (by decide +kernel)).follow
    ((guard (q:=-384) Link.e36 (by decide +kernel)).follow
    ((guard (q:=-486) Link.e43 (by decide +kernel)).follow
    ((guard (q:=-426) Link.e8 (by decide +kernel)).follow
    ((guard (q:=-48) Link.e56 (by decide +kernel)).follow
    ((guard (q:=12) Link.e29 (by decide +kernel)).follow
    ((guard (q:=-90) Link.e18 (by decide +kernel)).follow
    ((guard (q:=-192) Link.e65 (by decide +kernel)).follow
    ((guard (q:=-132) Link.e58 (by decide +kernel)).follow
    ((guard (q:=-552) Link.e40 (by decide +kernel)).follow
    ((guard (q:=-174) Link.e32 (by decide +kernel)).follow
    ((guard (q:=-276) Link.e31 (by decide +kernel)).follow
    ((guard (q:=-378) Link.e10 (by decide +kernel)).follow
    ((guard (q:=-480) Link.e35 (by decide +kernel)).follow
    ((guard (q:=-582) Link.e2 (by decide +kernel))))))))))))))))))
  exact h

theorem hold0 : Guard (total 0) (register false) (tail .hold) 16 (-204) := by
  have h := (guard (q:=-204) Link.e81 (by decide +kernel)).follow
    ((guard (q:=-144) Link.e6 (by decide +kernel)).follow
    ((guard (q:=234) Link.e95 (by decide +kernel)).follow
    ((guard (q:=294) Link.e28 (by decide +kernel)).follow
    ((guard (q:=192) Link.e51 (by decide +kernel)).follow
    ((guard (q:=252) Link.e13 (by decide +kernel)).follow
    ((guard (q:=150) Link.e64 (by decide +kernel)).follow
    ((guard (q:=210) Link.e60 (by decide +kernel)).follow
    ((guard (q:=-210) Link.e105 (by decide +kernel)).follow
    ((guard (q:=-150) Link.e70 (by decide +kernel)).follow
    ((guard (q:=-252) Link.e46 (by decide +kernel)).follow
    ((guard (q:=-192) Link.e10 (by decide +kernel)).follow
    ((guard (q:=-294) Link.e35 (by decide +kernel)).follow
    ((guard (q:=-396) Link.e2 (by decide +kernel)).follow
    ((guard (q:=-18) Link.e94 (by decide +kernel)).follow
    ((guard (q:=42) Link.e94 (by decide +kernel)).follow
    ((guard (q:=102) Link.e26 (by decide +kernel))))))))))))))))))
  exact h

theorem hold1 : Guard (total 1) (register false) (tail .hold) 16 (-204) := by
  have h := (guard (q:=-204) Link.e89 (by decide +kernel)).follow
    ((guard (q:=-144) Link.e11 (by decide +kernel)).follow
    ((guard (q:=-246) Link.e62 (by decide +kernel)).follow
    ((guard (q:=-186) Link.e80 (by decide +kernel)).follow
    ((guard (q:=-288) Link.e91 (by decide +kernel)).follow
    ((guard (q:=-228) Link.e73 (by decide +kernel)).follow
    ((guard (q:=-330) Link.e102 (by decide +kernel)).follow
    ((guard (q:=-270) Link.e97 (by decide +kernel)).follow
    ((guard (q:=-210) Link.e54 (by decide +kernel)).follow
    ((guard (q:=-150) Link.e23 (by decide +kernel)).follow
    ((guard (q:=-252) Link.e46 (by decide +kernel)).follow
    ((guard (q:=-192) Link.e10 (by decide +kernel)).follow
    ((guard (q:=-294) Link.e35 (by decide +kernel)).follow
    ((guard (q:=-396) Link.e2 (by decide +kernel)).follow
    ((guard (q:=-18) Link.e94 (by decide +kernel)).follow
    ((guard (q:=42) Link.e94 (by decide +kernel)).follow
    ((guard (q:=102) Link.e26 (by decide +kernel))))))))))))))))))
  exact h

theorem hold2 : Guard (total 2) (register true) (tail .hold) 16 (-204) := by
  have h := (guard (q:=-204) Link.e99 (by decide +kernel)).follow
    ((guard (q:=-144) Link.e80 (by decide +kernel)).follow
    ((guard (q:=-246) Link.e92 (by decide +kernel)).follow
    ((guard (q:=-186) Link.e74 (by decide +kernel)).follow
    ((guard (q:=-288) Link.e104 (by decide +kernel)).follow
    ((guard (q:=-228) Link.e79 (by decide +kernel)).follow
    ((guard (q:=-330) Link.e88 (by decide +kernel)).follow
    ((guard (q:=-270) Link.e87 (by decide +kernel)).follow
    ((guard (q:=-210) Link.e87 (by decide +kernel)).follow
    ((guard (q:=-150) Link.e75 (by decide +kernel)).follow
    ((guard (q:=-252) Link.e62 (by decide +kernel)).follow
    ((guard (q:=-192) Link.e34 (by decide +kernel)).follow
    ((guard (q:=-294) Link.e19 (by decide +kernel)).follow
    ((guard (q:=-396) Link.e39 (by decide +kernel)).follow
    ((guard (q:=-498) Link.e44 (by decide +kernel)).follow
    ((guard (q:=-438) Link.e44 (by decide +kernel)).follow
    ((guard (q:=-378) Link.e6 (by decide +kernel))))))))))))))))))
  exact h

theorem hold3 : Guard (total 3) (register true) (tail .hold) 16 (-204) := by
  have h := (guard (q:=-204) Link.e93 (by decide +kernel)).follow
    ((guard (q:=-144) Link.e24 (by decide +kernel)).follow
    ((guard (q:=-246) Link.e49 (by decide +kernel)).follow
    ((guard (q:=-186) Link.e11 (by decide +kernel)).follow
    ((guard (q:=-288) Link.e62 (by decide +kernel)).follow
    ((guard (q:=-228) Link.e80 (by decide +kernel)).follow
    ((guard (q:=-330) Link.e52 (by decide +kernel)).follow
    ((guard (q:=-270) Link.e82 (by decide +kernel)).follow
    ((guard (q:=-210) Link.e47 (by decide +kernel)).follow
    ((guard (q:=-150) Link.e11 (by decide +kernel)).follow
    ((guard (q:=-252) Link.e62 (by decide +kernel)).follow
    ((guard (q:=-192) Link.e34 (by decide +kernel)).follow
    ((guard (q:=-294) Link.e19 (by decide +kernel)).follow
    ((guard (q:=-396) Link.e39 (by decide +kernel)).follow
    ((guard (q:=-498) Link.e44 (by decide +kernel)).follow
    ((guard (q:=-438) Link.e44 (by decide +kernel)).follow
    ((guard (q:=-378) Link.e6 (by decide +kernel))))))))))))))))))
  exact h

theorem down0 : Guard (total 0) (register false) (tail .down) 16 (-204) := by
  have h := (guard (q:=-204) Link.e69 (by decide +kernel)).follow
    ((guard (q:=174) Link.e77 (by decide +kernel)).follow
    ((guard (q:=72) Link.e76 (by decide +kernel)).follow
    ((guard (q:=-30) Link.e101 (by decide +kernel)).follow
    ((guard (q:=30) Link.e60 (by decide +kernel)).follow
    ((guard (q:=-390) Link.e105 (by decide +kernel)).follow
    ((guard (q:=-330) Link.e70 (by decide +kernel)).follow
    ((guard (q:=-432) Link.e45 (by decide +kernel)).follow
    ((guard (q:=-372) Link.e45 (by decide +kernel)).follow
    ((guard (q:=-312) Link.e46 (by decide +kernel)).follow
    ((guard (q:=-252) Link.e10 (by decide +kernel)).follow
    ((guard (q:=-354) Link.e35 (by decide +kernel)).follow
    ((guard (q:=-456) Link.e2 (by decide +kernel)).follow
    ((guard (q:=-78) Link.e94 (by decide +kernel)).follow
    ((guard (q:=-18) Link.e94 (by decide +kernel)).follow
    ((guard (q:=42) Link.e94 (by decide +kernel)).follow
    ((guard (q:=102) Link.e26 (by decide +kernel))))))))))))))))))
  exact h

theorem down1 : Guard (total 1) (register false) (tail .down) 15 (-684) := by
  have h := (guard (q:=-684) Link.e15 (by decide +kernel)).follow
    ((guard (q:=-786) Link.e35 (by decide +kernel)).follow
    ((guard (q:=-888) Link.e0 (by decide +kernel)).follow
    ((guard (q:=-510) Link.e54 (by decide +kernel)).follow
    ((guard (q:=-450) Link.e54 (by decide +kernel)).follow
    ((guard (q:=-390) Link.e54 (by decide +kernel)).follow
    ((guard (q:=-330) Link.e23 (by decide +kernel)).follow
    ((guard (q:=-432) Link.e45 (by decide +kernel)).follow
    ((guard (q:=-372) Link.e45 (by decide +kernel)).follow
    ((guard (q:=-312) Link.e46 (by decide +kernel)).follow
    ((guard (q:=-252) Link.e10 (by decide +kernel)).follow
    ((guard (q:=-354) Link.e35 (by decide +kernel)).follow
    ((guard (q:=-456) Link.e2 (by decide +kernel)).follow
    ((guard (q:=-78) Link.e94 (by decide +kernel)).follow
    ((guard (q:=-18) Link.e94 (by decide +kernel)).follow
    ((guard (q:=42) Link.e94 (by decide +kernel)).follow
    ((guard (q:=102) Link.e26 (by decide +kernel))))))))))))))))))
  exact h

theorem down2 : Guard (total 2) (register true) (tail .down) 16 (-204) := by
  have h := (guard (q:=-204) Link.e38 (by decide +kernel)).follow
    ((guard (q:=-306) Link.e2 (by decide +kernel)).follow
    ((guard (q:=72) Link.e26 (by decide +kernel)).follow
    ((guard (q:=-30) Link.e90 (by decide +kernel)).follow
    ((guard (q:=30) Link.e84 (by decide +kernel)).follow
    ((guard (q:=90) Link.e85 (by decide +kernel)).follow
    ((guard (q:=150) Link.e72 (by decide +kernel)).follow
    ((guard (q:=48) Link.e100 (by decide +kernel)).follow
    ((guard (q:=108) Link.e60 (by decide +kernel)).follow
    ((guard (q:=-312) Link.e68 (by decide +kernel)).follow
    ((guard (q:=-252) Link.e9 (by decide +kernel)).follow
    ((guard (q:=-354) Link.e19 (by decide +kernel)).follow
    ((guard (q:=-456) Link.e39 (by decide +kernel)).follow
    ((guard (q:=-558) Link.e44 (by decide +kernel)).follow
    ((guard (q:=-498) Link.e44 (by decide +kernel)).follow
    ((guard (q:=-438) Link.e44 (by decide +kernel)).follow
    ((guard (q:=-378) Link.e6 (by decide +kernel))))))))))))))))))
  exact h

theorem down3 : Guard (total 3) (register true) (tail .down) 15 (-684) := by
  have h := (guard (q:=-684) Link.e25 (by decide +kernel)).follow
    ((guard (q:=-786) Link.e14 (by decide +kernel)).follow
    ((guard (q:=-888) Link.e35 (by decide +kernel)).follow
    ((guard (q:=-990) Link.e42 (by decide +kernel)).follow
    ((guard (q:=-930) Link.e44 (by decide +kernel)).follow
    ((guard (q:=-870) Link.e44 (by decide +kernel)).follow
    ((guard (q:=-810) Link.e5 (by decide +kernel)).follow
    ((guard (q:=-432) Link.e55 (by decide +kernel)).follow
    ((guard (q:=-372) Link.e55 (by decide +kernel)).follow
    ((guard (q:=-312) Link.e55 (by decide +kernel)).follow
    ((guard (q:=-252) Link.e24 (by decide +kernel)).follow
    ((guard (q:=-354) Link.e14 (by decide +kernel)).follow
    ((guard (q:=-456) Link.e35 (by decide +kernel)).follow
    ((guard (q:=-558) Link.e42 (by decide +kernel)).follow
    ((guard (q:=-498) Link.e44 (by decide +kernel)).follow
    ((guard (q:=-438) Link.e44 (by decide +kernel)).follow
    ((guard (q:=-378) Link.e6 (by decide +kernel))))))))))))))))))
  exact h

theorem up0 : Guard (total 0) (register false) (tail .up) 16 (-204) := by
  have h := (guard (q:=-204) Link.e81 (by decide +kernel)).follow
    ((guard (q:=-144) Link.e6 (by decide +kernel)).follow
    ((guard (q:=234) Link.e94 (by decide +kernel)).follow
    ((guard (q:=294) Link.e26 (by decide +kernel)).follow
    ((guard (q:=192) Link.e90 (by decide +kernel)).follow
    ((guard (q:=252) Link.e84 (by decide +kernel)).follow
    ((guard (q:=312) Link.e85 (by decide +kernel)).follow
    ((guard (q:=372) Link.e72 (by decide +kernel)).follow
    ((guard (q:=270) Link.e100 (by decide +kernel)).follow
    ((guard (q:=330) Link.e60 (by decide +kernel)).follow
    ((guard (q:=-90) Link.e105 (by decide +kernel)).follow
    ((guard (q:=-30) Link.e70 (by decide +kernel)).follow
    ((guard (q:=-132) Link.e46 (by decide +kernel)).follow
    ((guard (q:=-72) Link.e10 (by decide +kernel)).follow
    ((guard (q:=-174) Link.e35 (by decide +kernel)).follow
    ((guard (q:=-276) Link.e2 (by decide +kernel)).follow
    ((guard (q:=102) Link.e26 (by decide +kernel))))))))))))))))))
  exact h

theorem up1 : Guard (total 1) (register false) (tail .up) 17 (-204) := by
  have h := (guard (q:=-204) Link.e89 (by decide +kernel)).follow
    ((guard (q:=-144) Link.e11 (by decide +kernel)).follow
    ((guard (q:=-246) Link.e62 (by decide +kernel)).follow
    ((guard (q:=-186) Link.e80 (by decide +kernel)).follow
    ((guard (q:=-288) Link.e92 (by decide +kernel)).follow
    ((guard (q:=-228) Link.e86 (by decide +kernel)).follow
    ((guard (q:=-168) Link.e83 (by decide +kernel)).follow
    ((guard (q:=-108) Link.e13 (by decide +kernel)).follow
    ((guard (q:=-210) Link.e64 (by decide +kernel)).follow
    ((guard (q:=-150) Link.e60 (by decide +kernel)).follow
    ((guard (q:=-570) Link.e105 (by decide +kernel)).follow
    ((guard (q:=-510) Link.e70 (by decide +kernel)).follow
    ((guard (q:=-612) Link.e46 (by decide +kernel)).follow
    ((guard (q:=-552) Link.e10 (by decide +kernel)).follow
    ((guard (q:=-654) Link.e35 (by decide +kernel)).follow
    ((guard (q:=-756) Link.e2 (by decide +kernel)).follow
    ((guard (q:=-378) Link.e26 (by decide +kernel))))))))))))))))))
  exact h

theorem up2 : Guard (total 2) (register true) (tail .up) 16 (-204) := by
  have h := (guard (q:=-204) Link.e99 (by decide +kernel)).follow
    ((guard (q:=-144) Link.e80 (by decide +kernel)).follow
    ((guard (q:=-246) Link.e91 (by decide +kernel)).follow
    ((guard (q:=-186) Link.e73 (by decide +kernel)).follow
    ((guard (q:=-288) Link.e103 (by decide +kernel)).follow
    ((guard (q:=-228) Link.e98 (by decide +kernel)).follow
    ((guard (q:=-168) Link.e96 (by decide +kernel)).follow
    ((guard (q:=-108) Link.e78 (by decide +kernel)).follow
    ((guard (q:=-210) Link.e88 (by decide +kernel)).follow
    ((guard (q:=-150) Link.e87 (by decide +kernel)).follow
    ((guard (q:=-90) Link.e87 (by decide +kernel)).follow
    ((guard (q:=-30) Link.e75 (by decide +kernel)).follow
    ((guard (q:=-132) Link.e62 (by decide +kernel)).follow
    ((guard (q:=-72) Link.e34 (by decide +kernel)).follow
    ((guard (q:=-174) Link.e19 (by decide +kernel)).follow
    ((guard (q:=-276) Link.e39 (by decide +kernel)).follow
    ((guard (q:=-378) Link.e6 (by decide +kernel))))))))))))))))))
  exact h

theorem up3 : Guard (total 3) (register true) (tail .up) 17 (-204) := by
  have h := (guard (q:=-204) Link.e95 (by decide +kernel)).follow
    ((guard (q:=-144) Link.e28 (by decide +kernel)).follow
    ((guard (q:=-246) Link.e51 (by decide +kernel)).follow
    ((guard (q:=-186) Link.e13 (by decide +kernel)).follow
    ((guard (q:=-288) Link.e64 (by decide +kernel)).follow
    ((guard (q:=-228) Link.e60 (by decide +kernel)).follow
    ((guard (q:=-648) Link.e68 (by decide +kernel)).follow
    ((guard (q:=-588) Link.e71 (by decide +kernel)).follow
    ((guard (q:=-690) Link.e52 (by decide +kernel)).follow
    ((guard (q:=-630) Link.e82 (by decide +kernel)).follow
    ((guard (q:=-570) Link.e47 (by decide +kernel)).follow
    ((guard (q:=-510) Link.e11 (by decide +kernel)).follow
    ((guard (q:=-612) Link.e62 (by decide +kernel)).follow
    ((guard (q:=-552) Link.e34 (by decide +kernel)).follow
    ((guard (q:=-654) Link.e19 (by decide +kernel)).follow
    ((guard (q:=-756) Link.e39 (by decide +kernel)).follow
    ((guard (q:=-858) Link.e6 (by decide +kernel))))))))))))))))))
  exact h


end Field.Fence

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
