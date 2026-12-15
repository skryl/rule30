import Rule30.ForwardLoomLiftInsert

/-! Spacing is a local substitution on each symbol, including
delimiters. The last letter of each enlarged block is unchanged. -/
namespace Rule30.SparseTag.Lift
open Depth (group)

theorem groupSpace (n : Nat) : space (group n)=group (2*n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show space (group (n+1))=group 2++space (group n) from rfl,
      ih,←Depth.add,show 2+2*n=2*(n+1) by omega]

theorem one (a : Token) (d : Nat) : raise d [a]=group (2^d-1)++[a] := by
  induction d with
  | zero => rfl
  | succ d ih =>
    have h : ∀as bs,space (as++bs)=space as++space bs :=
      fun _ _ => List.flatMap_append
    rw [raise,ih,h,groupSpace,show space [a]=group 1++[a] from rfl,
      ←List.append_assoc,←Depth.add,Nat.pow_succ,show 2*(2^d-1)+1=2^d*2-1 by
        have := Nat.two_pow_pos d;omega]

end Rule30.SparseTag.Lift
