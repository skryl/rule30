import Rule30.TrackChimeSpindleTiming
import Rule30.QuickLibrarySteerTurn

namespace Rule30.TrackChime.Crank
open Rule30.DoubleRelay.Bobbin.Track hiding frame
open Rule30.DoubleRelay.Bobbin
open Rule30.HiddenTile.Ivy.Fifo (Word)
open Rule30.Quick.Seven.Library
open Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 1024
set_option maxRecDepth 6000

/-! An eastbound marker turns on a real encounter after an
unbounded number of identical local passes. The compensating bits
of the eastbound command occupy positions discarded by halving. -/

open Spindle (P trailer)

def h (m : Nat) := 12+612*m
def S (m : Nat) := 2^(h m)
def waits (m : Nat) := 8+2603*(S m/4194304)
def pin (m : Nat) := 2172+14*S m
def J (m : Nat) := 2171+14*S m+10*waits m
def T (m : Nat) := 11*waits m
def destination (m : Nat) := J m+waits m
def hops (m : Nat) := destination m/19
def gate (m : Nat) := 2172+S m*17
def base (m : Nat) : Row := fun j =>
  if j<↑(gate m) then Steer.Turn.seed (J m) j
  else (trailer[(j-↑(gate m)).toNat]?).getD false
def install (m : Nat) (b : Bool) :=
  Steer.Turn.send (base m) (J m) (waits m) (!b)
def word (m : Nat) (b : Bool) : Word :=
  List.ofFn fun j : Fin (S m*17) => install m b (2172+↑j.val)

theorem factor (m : Nat) : S (m+1)=S m*2^612 := by
  rw [S,S,h,h,Nat.mul_succ,←Nat.add_assoc,Nat.pow_add]

theorem large (m : Nat) : 4096+4194304*m≤S m := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [factor]
    have a := Nat.mul_le_mul_left (S m) (by decide +kernel : 1025≤2^612)
    omega

theorem residues (m : Nat) : S m%2603=1493 ∧ S m%12=4 := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [factor,Nat.mul_mod,Nat.mul_mod _ _ 12,ih.1,ih.2]
    decide +kernel

theorem room (m : Nat) : 451*waits m+31<S m ∧ m+8≤waits m := by
  have := large m
  unfold waits
  by_cases e : S m<4194304
  · omega
  omega

theorem alignment (m : Nat) :
    J m%137=0 ∧ destination m=19*hops m ∧ 3137+m≤hops m ∧ pin m%137=58 := by
  have := residues m
  have := large m
  unfold hops destination J pin waits
  omega

theorem whereAt (m : Nat) :
    (↑(J m):Int)+1-10*↑(waits m)=↑(pin m) ∧ pin m+T m=destination m+1 := by
  unfold pin T destination J;omega

theorem bounds (m : Nat) :
    (2172:Int)+13*↑(S m)<↑(J m)-461*↑(waits m) ∧
    J m+32<2172+15*S m ∧ 73+T m<↑(J m)-461*↑(waits m) := by
  have := room m
  unfold T J
  omega

theorem ready (m : Nat) : Steer.Present (base m) (J m) true := by
  have a := bounds m
  constructor
  · intro j l
    rw [base,if_pos (by unfold gate;omega)]
    exact (Steer.Turn.starts _).below _ l
  intro k l
  change k<32 at l
  rw [base,if_pos (by unfold gate;omega)]
  exact (Steer.Turn.starts _).window k l

theorem sameEast (m : Nat) : install m true=base m :=
  Steer.Turn.unchanged (ready m) _

theorem below (m : Nat) (b : Bool) (j : Int) (l : j<↑(J m)-461*↑(waits m)) :
    install m b j=Steer.base j := by
  have := alignment m
  rw [install,(Steer.Turn.exterior (ready m) (!b) (waits m)).1 _ l,Steer.wall,
    Steer.base,Steer.base]
  congr 2;omega

theorem above (m : Nat) (b : Bool) (j : Int) (l : ↑(pin m)<j) :
    install m b j=base m j :=
  (Steer.Turn.exterior (ready m) (!b) (waits m)).2 _ (by rw [(whereAt m).1];exact l)

end Rule30.TrackChime.Crank
