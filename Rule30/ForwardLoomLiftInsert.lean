import Rule30.ForwardLoomDepthHistory
import Rule30.ForwardLoomBooksHistory

/-! A transparent delay for any line of sparse tokens. A U
inserted before every letter is discarded, and the letter is
copied. Each layer costs one whole generated pass. -/
namespace Rule30.SparseTag.Lift
open Depth (Walk)

def space (xs : Line) := xs.flatMap fun x => [some true,x]
def raise : Nat → Line → Line
  | 0,xs => xs
  | d+1,xs => space (raise d xs)

theorem copies (a : Token) : Pass 7 [a] 0 [a] False := by
  cases a with
  | none => exact copy
  | some b =>
    cases b
    · exact Depth.keep false
    exact Depth.second

theorem pair (a : Token) : Pass 0 [some true,a] 0 [a] False :=
  app Depth.first (copies a)

theorem shrinks (xs : Line) : Pass 0 (space xs) 0 xs False := by
  induction xs with
  | nil => exact idle _
  | cons a xs ih => exact app (pair a) ih

theorem width (xs : Line) (d : Nat) : (raise d xs).length=2^d*xs.length := by
  have h (ys : Line) : (space ys).length=2*ys.length := by
    induction ys with
    | nil => rfl
    | cons a ys ih =>
      rw [show space (a::ys)=[some true,a]++space ys from rfl,List.length_append,
        ih,show [some true,a].length=2 from rfl,List.length_cons]
      omega
  induction d with
  | zero => simp [raise]
  | succ d ih => rw [raise,h,ih,Nat.pow_succ',Nat.mul_assoc]

theorem spread (xs ys : Line) (d : Nat) : raise d (xs++ys)=raise d xs++raise d ys := by
  induction d with
  | zero => rfl
  | succ d ih => rw [raise,ih,raise,raise,space,List.flatMap_append];rfl

theorem fill (d : Nat) : raise d []=[] := by
  induction d with
  | zero => rfl
  | succ d ih => rw [raise,ih];rfl

end Rule30.SparseTag.Lift
