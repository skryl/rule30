import Rule30.CouplerEchoClock
import Rule30.CouplerEchoAlarm

/-! A finite encoder independent of a and b except at their two pins.
There is no placement scan and no test of the future eastern tail. -/
namespace Rule30.Coupler.Echo
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock Top)
open Queue.Tower.Sentry.Canal (Lower lay lower upper trace Off Locked)
open Ruler (frame)
open DoubleTape (Returns)
open Copper
open Equal (pin roof position topPosition strict west)
open QueueVeto.Generated (rank ref anchor delay distance offset empty nonzero calm)
open QueueVeto.Contact (Onset)
open Duo (choose selectA selectB setup input count repeats)
open Pulse (Word)

def edge (q : Loop.Setup) := west q-41*11

def encoding : Encoding where
  left := Queue.Tower.Sentry.Canal.wall
  right := ⟨[false],by decide⟩
  start w := edge (choose w)+1
  data w := List.ofFn fun i : Fin (roof (choose w)-edge (choose w)).toNat =>
    start (choose w) (selectA w) (selectB w) (edge (choose w)+1+↑i.val)

theorem installed (n : Nat) (a b : Bool) :
    encoding.row (input n a b)=start (setup n) a b := by
  have z : choose (input n a b)=setup n := by
    rw [Duo.choose,show Duo.index (input n a b)=n by
        rw [Duo.index,Duo.sizeInput,Duo.count,Duo.repeats];omega]
  have x : selectA (input n a b)=a := by simp [selectA,input]
  have y : selectB (input n a b)=b := by simp [selectB,input]
  funext i
  rw [Encoding.row]
  simp only [encoding,z,x,y,List.length_ofFn]
  by_cases h : i≤edge (setup n)
  · rw [if_pos (by omega),Queue.Tower.Sentry.Canal.wall_read]
    have g : Lower (start (setup n) a b) (edge (setup n)) 0 :=
      (downstream (left (setup n) a b) 11).phase (by decide)
    have u := g (edge (setup n)+1-i-1).toNat
    rw [show edge (setup n)-↑(edge (setup n)+1-i-1).toNat=i by omega] at u
    exact u.symm
  rw [if_neg (by omega)]
  split
  · simp only [z,x,y,List.get_eq_getElem,List.getElem_ofFn,
      show edge (setup n)+1+↑(i-(edge (setup n)+1)).toNat=i by omega]
  rw [support (setup n) a b i (by omega)]
  simp [Period.read]

theorem independent (n : Nat) (a b u v : Bool) (i : Int)
    (l : i≠pin (setup n)) (m : i≠pin (setup n)-2) :
    encoding.row (input n a b) i=encoding.row (input n u v) i := by
  rw [installed,installed,start,start,if_neg l,if_neg m,if_neg l,if_neg m]

end Rule30.Coupler.Echo
