import Rule30.ForwardLoomSelect

/-! Four true tests physically initialize the signed register.
The first record is given four units of space to allow −2 or 0. -/
namespace Rule30.ForwardLoom.Select
open Books (main pad total ledger)
open Weave (score value Script points update)
open Balance (signed)
open SparseTag (Line)
open SparseTag.Select (opening charge)

def header : Script := [some true,some true,some true,some true]
def word (xs : Line) := header++(main 4 1 xs++pad xs)
def limit (n : Nat) := 2*total 4 n

theorem tally (xs : Line) (s : Bool) :
    (score (word xs) s:Int)-↑(limit xs.length)=
      2*signed (value (main 4 1 xs) s) (charge xs s) := by
  have h := ledger (by decide : 1≤4) xs s (opening s)
  rw [word,Balance.add,Balance.add,Books.free,limit,charge]
  have e : (score header s:Int)=2*signed s (opening s) ∧ value header s=s := by
    cases s <;> decide
  rw [e.2];omega

theorem verdict (xs : Line) (s : Bool) :
    score (word xs) s≠limit xs.length ↔ charge xs s≠0 := by
  have h := tally xs s
  unfold signed at h
  split at h <;> omega

end Rule30.ForwardLoom.Select
