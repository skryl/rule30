import Rule30.CompassBellApertureSevenSoundSelect

/-! The selected date is shared by one genuine first mark
and all m+1 productive companions at the same exterior data. -/
namespace Rule30.Watched.Control.Seven.Edge.Sound.Transfer
open Rotor.Front.Pair.Compass.Queue
open Rotor.Front.Pair.Compass.Queue renaming launch → ignite
open SparseTag (Bits)

def entry (v : Bits) := ignite 0 v
def nominal (v : Bits) := entry (project v)
def age (v : Bits) := rank (level v)-nominal v
def time (v : Bits) := period (level v)*age v
def stages (v : Bits) := scale (level v)*nominal v
def offset (v : Bits) := 40*stages v
def epoch (n : Nat) := period n*rank n
def origin (n : Nat) := Later.line (epoch n)
def first (v : Bits) := Shell.date (time v) (offset v)
def pin (v : Bits) := Shell.base (time v) (offset v)+33

namespace Data
variable (a : Data) (p : Nat) (l : p≤a.m) (b : Bool)

def pair (l : p≤a.m) : Envelope.Pair where
  plan := SparseTag.target
  raw := a.raw p
  index := index a.n
  gap := gap a.n p
  stride := 2^(site a.n-power a.n p)
  copies := odd a.n
  separates := .inl (a.difference p l)
  aligned := by
    have := bound a.n p l
    rw [gap,Nat.mul_right_comm,←Nat.pow_add,Nat.add_sub_of_le (by unfold site;omega)]
    rfl
  odd := by have := residue a.n;omega
  before := a.path p l
  marked := by
    change SparseTag.Mark (Flare.Focus.Path.state SparseTag.program (a.raw p true) (index a.n))
    rw [a.generated p l];exact ⟨rfl,rfl⟩
  sustained := fun _ i _ => a.sustained p l i

include l

theorem pairRank : (a.pair p l).rank=rank a.n := by
  change ignite (3*index a.n) (Flare.Focus.Path.state SparseTag.program (a.raw p true) (index a.n)).tape=_
  rw [a.generated p l];rfl

theorem pairAge : age (a.raw p b)=(a.pair p l).age := by
  rw [age,nominal,a.read p b l,a.readLevel p b l,Envelope.Pair.age,a.pairRank p l,
    ←a.constant p l];rfl

theorem stamp :
    entry a.filled+age (a.raw p b)=rank a.n := by
  have s := (a.pair p l).arrival
  rw [a.pairRank p l] at s
  rw [a.pairAge p l b,←a.constant p l];exact s

theorem fits : 533*stages (a.raw p b)+time (a.raw p b)=epoch a.n := by
  rw [stages,time,nominal,a.read p b l,a.readLevel p b l,←Nat.mul_assoc,←pace,
    ←Nat.mul_add,a.stamp p l b];rfl

theorem common :
    let v := a.raw p b
    time v=period a.n*(rank a.n-entry a.filled) ∧
    offset v=40*(scale a.n*entry a.filled) := by
  dsimp only [time,age,offset,stages,nominal]
  rw [a.readLevel p b l,a.read p b l]
  exact ⟨rfl,rfl⟩

end Data
end Rule30.Watched.Control.Seven.Edge.Sound.Transfer
