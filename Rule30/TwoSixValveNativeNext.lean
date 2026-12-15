import Rule30.TwoSixValveNativePriorityResult

/-!
The first two base-six digits have just sixteen possible residues.
They suffice to route the first two DECY instructions. At magnitude
one the second field is the untouched terminator.
-/
namespace Rule30.Two.Six.Valve.Native.Next
open Packet (evolve)

abbrev Case := Fin 16

def residue (c : Case) := [1,3,9,27,2,6,18,4,12,0,8,24,16,32,28,20][c.val]!
def date (c : Case) :=
  [4045,2765,7885,6861,5197,2381,333,3917,7501,1357,2125,5453,5965,6221,8013,77][c.val]!
def start (c : Case) := [
  536878404,536878426,536878429,536878427,536878447,536878462,536878461,536878454,
  536878459,536878456,536878440,536878457,536878453,536878441,536878455,536878443][c.val]!
def word (c : Case) := [
  993782815,993783040,993783064,993783042,993778464,993778289,993778293,993778369,
  993778285,993778280,993778481,993778283,993778372,993778482,993778370,993778484][c.val]!
def second (c : Case) := if residue c=1 then 7 else residue c/6
def letters (c : Case) := [6,residue c%6,second c]
def key (c : Case) := Log.table program ++ List.ofFn (fun i : Fin 9 =>
  ((letters c)[i.val/3]?.getD 7).testBit (i.val%3))
def index (i : Fin 13) := [28,26,25,23,22,20,14,13,8,7,4,2,1][i.val]!

theorem length (c : Case) : (key c).length=13 := by
  rw [key,List.length_append,List.length_ofFn,Log.header_length];rfl

set_option maxRecDepth 3000 in
theorem packed (c : Case) : Loader.pack (key c)=start c := by decide +revert +kernel

theorem observed (c : Case) (i : Fin 13) :
    (word c).testBit (index i)=(key c)[i.val]'(by rw [length];exact i.isLt) := by
  decide +revert +kernel

private def mul2 (c : Case) : Case := [4,5,6,6,7,8,9,10,11,9,12,8,13,14,15,7][c.val]!
private def mul3 (c : Case) : Case := [1,2,3,2,5,6,6,8,9,9,11,9,8,11,8,11][c.val]!

theorem closed (c : Case) :
    (∃ u : Case, 2*residue c%36=residue u) ∧
    (∃ v : Case, 3*residue c%36=residue v) := by
  have h : ∀ c, 2*residue c%36=residue (mul2 c) ∧ 3*residue c%36=residue (mul3 c) :=
    by decide +kernel
  exact ⟨⟨_,(h c).1⟩,⟨_,(h c).2⟩⟩

theorem cases_exist (x y : Nat) : ∃ c, Prime.pack x y%36=residue c := by
  induction x with
  | zero =>
    induction y with
    | zero => exact ⟨0,rfl⟩
    | succ y ih =>
      obtain ⟨c,g⟩ := ih
      rw [Prime.incY,←Nat.mul_mod_mod,g]
      exact (closed c).2
  | succ x ih =>
    obtain ⟨c,g⟩ := ih
    rw [Prime.incX,←Nat.mul_mod_mod,g]
    exact (closed c).1

end Rule30.Two.Six.Valve.Native.Next
