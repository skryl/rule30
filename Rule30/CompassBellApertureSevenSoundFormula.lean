import Rule30.CompassBellApertureSevenSoundLoaded

/-! A direct installation formula. Calibration uses two lengths,
timing uses the prefix and size, and the raw input supplies only
its own initial launch rank. -/
namespace Rule30.Watched.Control.Seven.Edge.Sound.Extended
open Rotor.Front.Pair.Compass.Queue
open Rotor.Front.Pair.Compass.Queue renaming launch → ignite
open Flare
open Focus.Path (seed)
open SparseTag

def prog := Envelope.extend SparseTag.target
def offset (p n : Nat) := (seed prog).align (Tide.address p n+1) (Tide.rank p n)
  (Tide.gap p n) (Tide.stride n) false
private def select (p : CTS.Program) (k r : Nat) : Shell.Choice where
  ref := Focus.age (seed p) r
  k := k
  order := Focus.orderOf (Fast.raw p)
  power := Focus.power (Fast.raw p)

def choice (p n : Nat) := select prog (Tide.address p n+1) (offset p n)

def formula (xs : Bits) (n e : Nat) :=
  (choice xs.length n).mount e (Tide.age xs n)

variable (xs : Bits) (n : Nat)

theorem rank : (pair xs n).rank=Tide.rank xs.length n := by
  change ignite (Tide.address xs.length n)
    (Focus.Path.state SparseTag.program (Tide.raw xs n true) (Tide.index xs.length n)).tape=_
  rw [Tide.generated];rfl

theorem age : (pair xs n).age=Tide.age xs n := by
  rw [Envelope.Pair.age,rank];rfl

theorem direct : (pair xs n).offset=offset xs.length n := by
  have l : ¬Tide.entry xs n false<Tide.entry xs n true := by rw [Tide.difference];omega
  have a : (pair xs n).reversed=false := decide_eq_false l
  rw [Envelope.Pair.offset,Envelope.Pair.pivot,a,if_neg (by decide),rank];rfl

theorem mounted (e : Nat) : (pair xs n).feed e=formula xs n e := by
  have u : (pair xs n).choice=choice xs.length n := by
    change select prog (Tide.address xs.length n+1) (pair xs n).offset=_
    rw [direct];rfl
  rw [Envelope.Pair.feed,u,age];rfl

theorem spelled (w : Bits) :
    code.row w=(formula (Tide.flags w) (Tide.depth w) (ignite 0 w)).physical := by
  rw [code,Shell.encoded,strip,←mounted];rfl

end Rule30.Watched.Control.Seven.Edge.Sound.Extended
