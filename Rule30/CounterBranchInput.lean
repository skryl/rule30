import Rule30.CounterBranchPath

/-!
Only sites 62 and 63 carry input. A blank at 64 in the initial
row becomes the generated conjunction at the second step.
-/
namespace Rule30.CounterBranch
open Carrier (ray Agree)
open Transit.Wake

def word (a b : Bool) :=
  0x21be3fc8e06d067e ||| (a.toNat <<< 62) ||| (b.toNat <<< 63)

def input (a b : Bool) := row (word a b)

def route : Bool → Nat
  | false => 0x13742bd0d539b661be3fc8e06d067e
  | true  => 0x1e9208266a2d361be3fc8e06d067e

def addr : Bool → Nat
  | false => 120
  | true => 114

theorem literal (a b : Bool) :
    input a b 62=a ∧ input a b 63=b ∧ input a b 64=false := by
  decide +revert +kernel

theorem common (a b : Bool) : Agree 61 (input a b) (input false false) := by
  have e : clip (word a b) 62=clip (word false false) 62 := by decide +revert +kernel
  exact agrees e

theorem blank (a b : Bool) (i : Int) (l : 64≤i) : input a b i=false := by
  have e : word a b<2^64 := by decide +revert +kernel
  rw [input,row,if_neg (by omega)]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le e
    (Nat.pow_le_pow_right (by decide) (by omega)))

theorem gate (a b : Bool) : ray (input a b) 2 64=(a && b) := by
  have e : (strip (word a b) 2).testBit 64=(a && b) := by decide +revert +kernel
  rw [strip_bit] at e
  exact e

theorem through (a b c : Bool) : Agree 63 (ray (input a b) 2) (ray (input c c) 2) := by
  have e := (common a b).after 2
  have f := (common c c).after 2
  have table (x y u : Bool) (k : Fin 2) :
      (strip (word x y) 2).testBit (62+k.val)=(strip (word u u) 2).testBit (62+k.val) := by
    decide +revert +kernel
  intro i l
  by_cases g : i≤61
  · exact (e _ g).trans (f _ g).symm
  have eq := table a b c ⟨(i-62).toNat,by omega⟩
  change (strip _ 2).testBit (62+(i-62).toNat)=(strip _ 2).testBit (62+(i-62).toNat) at eq
  rw [strip_bit,strip_bit,show (↑(62+(i-62).toNat:Nat):Int)=i by omega] at eq
  exact eq

theorem latch (c : Bool) : Agree 64 (ray (input c c) 6) (row (route c)) := by
  have t : clip (strip (word c c) 6) 65=clip (route c) 65 := by decide +revert +kernel
  exact strip_eq (by decide : 3∣6) t

theorem branch (c : Bool) : Path (row (route c)) 6 64 (addr c) := by
  exact checked (i:=64) (by decide +revert +kernel)

theorem low (c : Bool) : Rail (row (route c)) 3 8 := by
  have h : Path (row (route c)) 3 7 8 := checked (i:=7) (j:=8) (by decide +revert +kernel)
  exact h.rail

end Rule30.CounterBranch
