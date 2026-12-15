import Rule30.ForwardLoomLiftLanguage

/-! A generated U or D at phase zero is data. Neither token
marks. The later outcome can depend on this one bit in either
direction, separately for each operand pair. -/
namespace Rule30.SparseTag.Select
open Rotor.Front.Pair.Compass.Bell.Aperture.Digits.Reflect (rank put)
open Books (account)

def opening (b : Bool) : Int := if b then -2 else 0
def charge (xs : Line) (b : Bool) := account 4 1 (opening b) xs
def row (x : Bits) (b : Bool) := false::false::b::x

theorem exact (x : Bits) (ys : Records) (b : Bool) :
    charge (Books.body x ys) b=0 ↔ zero (row x b::ys) := by
  have h := Books.independent (by decide : 1≤4) (show Books.Small 4 (opening b)
    by cases b <;> unfold Books.Small opening <;> decide) x ys
  have g : Books.push 1 (opening b) x=rank (row x b) := by
    have e := Books.stretch 1 (opening b) x
    rw [Int.natCast_one,Int.one_mul,Int.one_mul] at e
    rw [e]
    cases b <;> rfl
  rw [charge,h,g]
  simp [zero]

theorem position (m n : Nat) (b : Bool) :
    rank (row (body m n) b)=(m:Int)+2*↑b.toNat-n-1 := by
  rw [row,rank,List.foldl_cons,List.foldl_cons,List.foldl_cons,body,List.foldl_append,
    drop,List.foldl_cons,drop]
  cases b <;> simp [put] <;> omega

end Rule30.SparseTag.Select
