import Rule30.CompassBellApertureSevenSoundReference

/-! The entire row at the new origin is an ordinary moving frame.
An odd factor 6929 preserves the header and the locations of all
taps, and makes every full strobe a multiple of 533. -/
namespace Rule30.Watched.Control.Seven.Edge.Sound.Frame
open Rotor.Front.Pair.Compass.Queue
open Flare
open SparseTag
open ForwardLoom.Lens

def fresh (q : Fast.Clock) (a e : Nat) :=
  stretch (Focus.age q (factorP*a)) 433 e

theorem rates (q : Fast.Clock) (a e : Nat) :
    (fresh q a e).x=q.row (factorP*a) ∧
    (fresh q a e).E=e ∧ (fresh q a e).P=q.P*factorP := ⟨rfl,rfl,rfl⟩

theorem tap (q : Fast.Clock) (a e j : Nat) :
    (fresh q a e).tap j=q.tap j := by
  rw [fresh,ForwardLoom.Lens.tap,Focus.location]

theorem maintained {q : Fast.Clock} {prog : CTS.Program} (h : q.Loaded prog) (a e : Nat) :
    (fresh q a e).Loaded prog := by
  have g := ForwardLoom.Lens.table (Focus.age q (factorP*a)) 433 e (Fast.raw prog).length
  exact g.trans (Focus.agedLoaded _ _ h)

def clock (xs : Bits) (n : Nat) (b : Bool) :=
  fresh (installed xs.length n b).clock (inputAge xs) (Tide.entry xs n b)

def physical (xs : Bits) (n : Nat) (b : Bool) :=
  Ruler.frame (installed xs.length n b).physical (delay xs)

variable (xs : Bits) (n : Nat) (b : Bool)

theorem loaded : (clock xs n b).Loaded Extended.prog := maintained (ready _ _ _) _ _

theorem literal : (clock xs n b).E=Tide.entry xs n b := rfl

theorem pace : (clock xs n b).P=period := rfl

theorem unique : (clock xs n b).tap (Later.count xs.length n)=bare xs.length n := by
  rw [clock,tap]
  exact aligned _ _ _

private theorem same (q : Shell.Feed) (u : Nat) :
    q.clock.row u=Ruler.frame q.physical (q.ref.P*u) := rfl

theorem liveRow : (clock xs n b).x=physical xs n b := by
  rw [clock,(rates _ _ _).1,same,physical,advancing]
  change Ruler.frame _ (Later.ref.P*(factorP*inputAge xs))=_
  rw [period,Nat.mul_assoc]

theorem entered : Shell.At (physical xs n b) (opening xs n) (40*stages xs) b :=
  shifted (active _ _ _) (fits xs n)

theorem signal :
    let t := opening xs n
    (clock xs n b).tap (Later.count xs.length n)+↑t=position xs n ∧
      run (physical xs n b) t (position xs n)=b := by
  refine ⟨?_,(entered xs n b).2⟩
  rw [unique]
  exact port xs n

end Rule30.Watched.Control.Seven.Edge.Sound.Frame
