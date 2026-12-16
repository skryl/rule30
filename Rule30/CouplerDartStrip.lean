import Rule30.CouplerDartShield
import Rule30.CouplerDartResult

/-! A bound of four cells, independent of the dyadic gap and command
index, suffices to vary both inputs on the command row. At every tick
from the read through contact the lower signal occupies at most three. -/
namespace Rule30.Coupler.FixedPair
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock Top)
open Queue.Binary (age parse Move)
open Queue.Tower.Sentry.Canal
open Copper
open Copper.Dart (Ray Socket distance lane Ready flight placement sample latency)
open Duo (active negative)
open Ruler (frame)
open Repetition

namespace Ribbon

def width (g t : Nat) := span (Dart.even g) (cycle false (flight g-t))

theorem boundedWidth (g t : Nat) : 0≤width g t ∧ width g t≤2 := by
  unfold width span
  cases Dart.even g <;> split <;> decide

variable (s : Socket) (a b : Bool)

theorem strip (t : Nat) (u : t≤flight (s.g true)) (i : Int) :
    let g := s.g true
    let l := s.lower true+↑t
    run (seed s a false) (s.time+t) i≠run (seed s a true) (s.time+t) i ↔
      l-width g t≤i ∧ i≤l := by
  by_cases z : 1<s.g true
  · exact (shield s a z t u).difference i
  have f : flight (s.g true)=0 := by unfold flight;omega
  have e : width (s.g true) 0=0 := by rw [width,f];rfl
  have w : westPin s=s.lower true := by
    have p := (placement (s.positive true)).2
    rw [f,Int.natCast_zero] at p
    unfold westPin Dart.Socket.lower Dart.Socket.upper Dart.Socket.base;omega
  dsimp only
  rw [show t=0 by omega,e,show s.time+0=s.contact true by rw [Dart.Socket.contact,f],
    exactLower,w,Int.natCast_zero,Int.add_zero,Int.sub_zero]
  omega

theorem localDifference (i : Int) :
    target s a false i≠target s a true i ↔
    s.lower true-width (s.g true) 0≤i ∧ i≤s.lower true := by
  have z := strip s a 0 (Nat.zero_le _) i
  dsimp only at z
  rwa [Nat.add_zero,installed,installed,Int.natCast_zero,Int.add_zero] at z

def mask (i : Int) := decide (s.lower true-width (s.g true) 0≤i ∧ i≤s.lower true)

def punched : Row := fun i =>
  (target s false false i ^^ (a && decide (i=s.upper true))) ^^ (b && mask s i)

theorem exactMask : target s a b=punched s a b := by
  funext i
  have g : target s a false i=(target s false false i ^^ (a && decide (i=s.upper true))) := by
    by_cases f : i=s.upper true
    · rw [f,(pins s a false).1,(pins s false false).1];simp
    rw [sameExceptHead s a false false i f];simp [f]
  rw [punched,←g]
  cases b
  · simp
  rw [Bool.true_and,mask]
  have z := localDifference s a i
  by_cases j : s.lower true-width (s.g true) 0≤i ∧ i≤s.lower true
  · rw [decide_eq_true j,Bool.xor_true]
    exact Bool.eq_not_of_ne (Ne.symm (z.mpr j))
  rw [decide_eq_false j,Bool.xor_false]
  exact (Classical.byContradiction (fun k => j (z.mp k))).symm

theorem encode (n : Nat) :
    encoding.row (Fuse.input n a b)=
      Edge.rewind (punched (rig n) a b) (Dart.final (rig n) true+↑(tick n)) (tick n) := by
  rw [encoded,start,seed,exactMask,Dart.final,tick,Int.sub_add_cancel]

theorem generated (n : Nat) (t : Nat) (l : tick n≤t) (h : t≤contact n) (i : Int) :
    let s := rig n
    let j := s.lower true+↑(t-tick n:Nat)
    run (x n a false) t i≠run (x n a true) t i ↔
      j-width (s.g true) (t-tick n)≤i ∧ i≤j := by
  unfold tick at l
  unfold contact Dart.Socket.contact at h
  have z := strip (rig n) a (t-(rig n).time) (by omega) i
  rw [Nat.add_sub_of_le l] at z
  rw [x,x,encoded,encoded]
  exact z

end Ribbon
end Rule30.Coupler.FixedPair
