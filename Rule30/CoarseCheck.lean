import Rule30.CoarseForbidden

/-! Finite certificates for the positive cases. Entries are
listed east to west, in the order read by a block label. -/
namespace Rule30.Coarse

def words : List (List Bool) := [
  [],
  [false,false],
  [true,false],
  [true,true],
  [false,false,false],
  [false,true,false],
  [true,false,true],
  [true,true,true],
  [false,false,false,false],
  [false,false,true,false],
  [false,false,true,true],
  [false,true,false,false],
  [false,true,false,true],
  [false,true,true,false],
  [true,false,false,true],
  [true,false,true,false],
  [true,false,true,true],
  [true,true,false,false],
  [true,true,false,true],
  [true,true,true,true],
  [false,false,false,true,false],
  [false,false,true,false,false],
  [false,true,false,false,false],
  [false,true,false,true,false],
  [true,false,false,false,true],
  [true,false,false,true,false],
  [true,false,true,false,true],
  [true,false,true,true,false],
  [true,false,true,true,true],
  [true,true,false,false,false],
  [true,true,false,true,true],
  [true,true,true,false,true],
  [false,false,false,true,false,false],
  [false,false,true,false,false,false],
  [false,true,true,false,false,false],
  [true,true,true,false,false,true],
  [false,true,true,false,true,false,true,false],
  [true,false,true,false,true,false,false,true],
  [false,true,false,false,true,false,false,true,false],
  [true,false,false,true,false,true,false,false,true]]

/-- Sixteen rows, with columns 0 through 15. Zero denotes no word required. -/
def codes : List Nat := [
   2, 6, 3, 6, 3,24, 7,14, 3,18, 6, 6, 3,10, 7, 0,
   3, 6, 7, 5, 7,14,37,25, 3,30,19,12, 7,10, 0,13,
   3,18, 3,18, 6,39,15,15, 7,31, 7,20,12, 0, 5, 5,
   3,16, 7, 0,12,12,27, 6, 7,32,19, 9, 0,21,23, 5,
   3,16, 3,30, 3,17, 7,17, 7,35,19, 0, 7,29,19,17,
   6, 6,19,15, 7, 0, 0,13,19, 0, 0,38,19,10,21,21,
   7,28, 7,33,15, 0, 0,21,37, 0, 0,20,27,34,23, 9,
   7,22,19,11, 5, 5,23, 5, 0,22,21,11,23,11, 5, 5,
   6, 6,16,26,18,30,28, 0, 6,26, 6, 6,16, 8,22, 4,
  18,26,35,25,31, 0, 0,36,30, 0, 0,12,32, 4,22, 4,
  24,30,17, 8,39, 0, 0, 8,14, 0, 0, 4,12, 8, 5, 4,
  10, 8,29, 4, 0, 8,34, 4,10, 4,10, 1,21, 1,11, 1,
   6,26,30, 0,18, 8,33, 4, 5,25,15,15, 0, 4,11, 1,
   6, 6, 0,15,20, 4,20, 4,12,12,38, 5, 9, 1,11, 1,
  14, 0,17, 4,15, 8,21, 1,25,36,13, 4, 6, 4, 5, 1,
   0, 4,17, 1, 5, 4, 9, 1,13, 4,21, 1, 5, 1, 5, 1]

def certificate (n : Nat) : List Bool := words[(codes[n]?.getD 0)]?.getD []

def valid (n : Nat) : Bool :=
  decide (n ∈ sixteen) ||
    (if certificate n=[] then decide (Skip (wolfram n))
     else decide (2≤(certificate n).length) && decide ((certificate n).length≤9) &&
       !appears (wolfram n) (certificate n))

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 10000 in
theorem checked : ∀n : Fin 256,valid n.val=true := by decide +kernel

theorem alternative {n : Nat} (e : n<256) (h : n∉sixteen) : Binary (wolfram n) := by
  have a : valid n=true := checked ⟨n,e⟩
  unfold valid at a
  rw [decide_eq_false h,Bool.false_or] at a
  split at a
  · exact Skip.binary (of_decide_eq_true a)
  simp only [Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at a
  exact missing a.1.1 a.1.2 a.2

end Rule30.Coarse
