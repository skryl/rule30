import Rule30.StripSearch

/-!
Rule 30 with the eight-tick clock. We search for a long run that
avoids an enabled input (0,1), or a long run with every sum high.
Both searches use complete sets of patterns, with no seed length limit.
-/

namespace Rule30.StripBits

def allowed (high : Bool) (h t : Nat) :=
  let clock := if t%8=7 then all ^^^ mask h else mask h
  if t%8≠0 then clock else
  let q := mask (h+1)
  let f := mask (h+2)
  let a := mask (h+3)
  let r := mask (h+4) ||| mask (h+5)
  let valid := (all ^^^ (q ^^^ f)) &&& (q ||| (all ^^^ a))
  let test := if high then q &&& (a ^^^ r) else all ^^^ (q &&& (all ^^^ a) &&& r)
  clock &&& valid &&& test

def trial (high : Bool) (t : Nat) : Nat → List Nat
  | 0 => [allowed high 0 t]
  | h+1 => allowed high (h+1) t :: trial high (t+1) h

set_option maxRecDepth 8000
set_option maxHeartbeats 30000000

theorem high_limit : (search 4 64 (trial true 0 64) 3).headD 1 = 0 := by decide +kernel

theorem load_limit : (search 2 128 (trial false 0 128) 12).headD 1 = 0 := by decide +kernel

end Rule30.StripBits
