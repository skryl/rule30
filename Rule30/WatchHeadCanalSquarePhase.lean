import Rule30.WatchHeadCanalSquareGap

/-! Select a single phase for the whole length. This is a
bounded scan of the reference column independent of the offered
input, including both the location and the form of its deletion. -/
namespace Rule30.SparseTag.Square
open Rotor.Front.Pair.Compass.Queue (launch)
open Rotor.Front.Pair.Compass.Queue.Flare
open Focus.Path (seed)
open Cable.Octet (Column choose score total common)
set_option maxRecDepth 4500

def column (n : Nat) : Column where
  value k := (seed program).row k ((seed program).tap (address n+1))
  half := 2^(address n+1)
  positive := Nat.two_pow_pos _
  opposite _ := Bool.eq_not_of_ne ((seed program).front ..).1

def scanScore (n r i : Nat) := (column n).matchAt (start n i) (stepSize n i) r
def best (n : Nat) := choose (scanScore n) n (column n).interval
def normalize (n r : Nat) :=
  if (column n).value (r+rank n) then r else r+(column n).half
def phase (n : Nat) := normalize n (best n)
def reference (n : Nat) := Focus.age (seed program) (phase n)
def signed (n : Nat) (w : Bits) :=
  (column n).value (phase n+(launch 0 w+age n))
def present (n i : Nat) := signed n (defect n i false) || signed n (defect n i true)
def tally (n : Nat) := total (fun i => (present n i).toNat) n

variable (n : Nat)

theorem normal (r : Nat) : (column n).value (normalize n r+rank n)=true := by
  unfold normalize
  split
  · assumption
  rename_i h
  rw [Nat.add_right_comm,(column n).opposite,Bool.eq_false_iff.mpr h]
  rfl

theorem high : signed n (intact n)=true := by
  rw [signed,arrival]
  exact normal n _

theorem probe (w : Bits) :
    let q := reference n
    q.row (launch 0 w+age n) (q.tap (address n+1))=signed n w := by
  dsimp only [reference]
  rw [Focus.aged,Focus.location,signed,column]

theorem budget : n≤8*Cable.Octet.score (scanScore n) n (best n) := by
  have e : 0<(column n).interval := Nat.add_pos_left (column n).positive _
  exact Cable.Octet.dense _ _ _ e fun i _ => (column n).eligible _ _

theorem value (i : Nat) (l : i≤n) :
    scanScore n (best n) i=(present n i).toNat := by
  have a : scanScore n (best n) i=scanScore n (phase n) i := by
    rw [phase,normalize]
    split
    · rfl
    exact ((column n).inverted ..).symm
  have v : (column n).value (phase n+rank n)=true := normal n _
  rw [a,scanScore,Column.matchAt,Nat.add_assoc (phase n) (start n i) (8*stepSize n i),
    sizeFits n i l,v,present,signed,signed,shifted n i false l,shifted n i true l,
    show Bool.toNat false=0 from rfl,show Bool.toNat true=1 from rfl,Nat.zero_mul,
    Nat.one_mul,Nat.add_zero,Nat.add_assoc]
  cases (column n).value (phase n+start n i) <;>
    cases (column n).value (phase n+(start n i+stepSize n i)) <;> decide

theorem dense : n≤8*tally n := by
  have h := Cable.Octet.sum_le (scanScore n (best n)) (fun i => (present n i).toNat) n
    (fun i l => Nat.le_of_eq (value n i (Nat.le_of_lt l)))
  exact Nat.le_trans (budget n) (Nat.mul_le_mul_left _ h)

end Rule30.SparseTag.Square
