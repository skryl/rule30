import Rule30.CompassBellApertureSevenSoundInterval

/-! Tide with a single modified marked appendant. Candidate timing
uses only the prefix and size. No extra source states are inserted. -/
namespace Rule30.Watched.Control.Seven.Edge.Sound.Extended
open Rotor.Front.Pair.Compass.Queue
open Flare
open Envelope
open SparseTag

def pair (xs : Bits) (n : Nat) : Envelope.Pair where
  plan := SparseTag.target
  raw := Tide.raw xs n
  index := Tide.index xs.length n
  gap := Tide.gap xs.length n
  stride := Tide.stride n
  copies := Tide.count n
  separates := .inl (Tide.difference xs n)
  aligned := Tide.strideEq xs.length n
  odd := Tide.odd n
  before := Tide.path xs n
  marked := Tide.marked xs n
  sustained := fun _ j _ => Tide.sustained xs n j

def strip (w : Bits) := (pair (Tide.flags w) (Tide.depth w)).strip w
def code := Shell.encode strip

variable (xs : Bits) (n : Nat) (b : Bool)

theorem encoded :
    code.row (Tide.raw xs n b)=(pair xs n).physical b := by
  rw [code,Shell.encoded,strip,Tide.scale,Tide.recover];rfl

theorem shared :
    (code.data (Tide.raw xs n b)).length=((pair xs n).paint 0).width := by
  rw [code,Shell.width,strip,Tide.scale,Tide.recover];rfl

theorem period : (Focus.Path.seed (Envelope.extend SparseTag.target)).P=2^35 :=
  (Focus.power _).trans rfl

theorem sameTime : (pair xs n).time=128*Tide.time xs n := by
  change (Focus.Path.seed (Envelope.extend SparseTag.target)).P*Focus.Path.elapsed SparseTag.program (Tide.raw xs n true) (Tide.index xs.length n)=_
  rw [period,Tide.time,Tide.period,Tide.ageEq,←Nat.mul_assoc]

theorem inside (j : Nat) (h : j≤128*Tide.time xs n) :
    let q := pair xs n
    let k := Tide.index xs.length n
    let u := Shell.date (128*Tide.time xs n) j
    q.start true k<u ∧ u<q.start true (k+1) ∧ Break (view (code.row (Tide.raw xs n true)) j) u := by
  have g := (pair xs n).timer j (by rw [sameTime];exact h)
  rw [sameTime,Envelope.Pair.encoded] at g
  rw [encoded]
  exact g

end Rule30.Watched.Control.Seven.Edge.Sound.Extended
