import Rule30.CompassBellApertureSevenSoundSchedule

/-! A reference board for an arbitrary suffix rank. The same
activation date, calibrated phase, moving tap and receiver apply
at every suffix of the prescribed length. -/
namespace Rule30.Watched.Control.Seven.Edge.Sound.Frame
open Rotor.Front.Pair.Compass.Queue
open Flare
open SparseTag

def calibration (p n : Nat) :=
  Later.ref.align (Later.count p n) (factorP*Tide.rank p n)
    (factorP*Tide.gap p n) (Tide.stride n) false
def reference (p n : Nat) : Shell.Choice where
  ref := Focus.age Later.ref (calibration p n)
  k := Later.count p n
  order := Focus.orderOf (Fast.raw Extended.prog)
  power := Focus.power (Fast.raw Extended.prog)
def board (p n e : Nat) := (reference p n).mount (factorP*e) (factorP*hold p n)
def installed (p n : Nat) (b : Bool) := board p n (high p n b)
def bare (p n : Nat) := Later.line (start p n)

variable (p n : Nat)

theorem phase (b : Bool) :
    let q := (reference p n).ref
    q.row (factorP*high p n b+factorP*hold p n) (q.tap (Later.count p n))=b := by
  have e : factorP*Tide.gap p n*Tide.stride n=
      2^Later.count p n*(factorP*Tide.count n) := by
    rw [Nat.mul_assoc,Tide.strideEq,Nat.mul_left_comm];rfl
  have o : (factorP*Tide.count n)%2=1 := by rw [Nat.mul_mod,Tide.odd,factorEq]
  have a := Later.ref.pair (Later.count p n) (factorP*Tide.rank p n)
    (factorP*Tide.gap p n) (Tide.stride n) _ false e o
  dsimp only [reference,calibration]
  rw [Focus.aged,Focus.location]
  cases b
  · rw [gap,Nat.mul_add,show factorP*high p n true+factorP*Tide.gap p n+factorP*hold p n=
      factorP*Tide.gap p n+(factorP*high p n true+factorP*hold p n) by omega,
      ←Nat.mul_add,stamp,←Nat.add_assoc]
    exact a.2
  rw [←Nat.mul_add,stamp]
  exact a.1

theorem epoch (e : Nat) : (board p n e).t=start p n := by
  change Later.ref.P*(factorP*hold p n)=_
  rw [start,period,Nat.mul_assoc]

theorem active (b : Bool) :
    Shell.At (installed p n b).physical (start p n) 0 b := by
  rw [←epoch p n (high p n b)]
  exact (reference p n).aim (e:=factorP*high p n b) (u:=factorP*hold p n) (phase p n b)

theorem prepared (e : Nat) :
    Shell.Prepared (run (board p n e).physical (start p n)) (Shell.base (start p n) 0) := by
  rw [←epoch p n e]
  exact (board p n e).waiting

theorem aligned (e : Nat) : (board p n e).clock.tap (Later.count p n)=bare p n := by
  have g : (board p n e).clock.tap (Later.count p n)=(board p n e).ray :=
    (board p n e).selected
  rw [g,Shell.Feed.ray,Shell.Feed.mouth,Shell.Feed.endAt,epoch];rfl

theorem ready (e : Nat) : (board p n e).clock.Loaded Extended.prog :=
  (reference p n).loaded (Focus.agedLoaded _ _ (Focus.literal Extended.prog)) _ _

theorem placed (e f : Nat) (i : Int) (h : i<Shell.base (start p n) 0+33) :
    run (board p n e).physical (start p n) i=run (board p n f).physical (start p n) i := by
  rw [←epoch p n e] at h ⊢
  exact (reference p n).common (factorP*e) (factorP*f) (factorP*hold p n) i h

end Rule30.Watched.Control.Seven.Edge.Sound.Frame
