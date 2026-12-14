import Rule30.StripSearch

/-!
Every nine passes include an active NAND with the immediately
following site high. The strip search excludes a run of nine misses.
-/
namespace Rule30.Quick.Issue
open StripBits

def allowed (h t : Nat) :=
  let clock := if t%8=7 then all ^^^ mask h else mask h
  if t%8≠0 then clock else
  let q := mask (h+1)
  let f := mask (h+2)
  let a := mask (h+3)
  let b := mask (h+4)
  let c := mask (h+5)
  let d := mask (h+6)
  let valid := (all ^^^ (q ^^^ f)) &&& (q ||| (all ^^^ a))
  let test := q &&& (b ^^^ (c ||| d))
  clock &&& valid &&& (all ^^^ test)

def trial (t : Nat) : Nat → List Nat
  | 0 => [allowed 0 t]
  | h+1 => allowed (h+1) t :: trial (t+1) h

set_option maxRecDepth 9999 in
set_option maxHeartbeats 35000000 in
theorem bound : (search 2 64 (trial 0 64) 6).headD 1 = 0 := by decide +kernel

end Rule30.Quick.Issue
