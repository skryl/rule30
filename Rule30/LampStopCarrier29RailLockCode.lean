import Rule30.Basic

/-! The 58-tick divider output, stored as the two masks (center, center OR right).
A new ray has uniquely determined values after choosing its starting bit.
Failure to close means a period longer than 58 is needed. -/
namespace Rule30.LampStop.Carrier29.RailLock
set_option Elab.async false

structure Face where
  high : Nat
  any : Nat
  deriving DecidableEq

def first : Face := ⟨0x15555555ab2ead4,0x17ffff55fbafff4⟩
def rotated : Face := ⟨0x1a8aaaaaaad5975,0x3e8bffffaafdd7f⟩
def rail := 0x151228c6af13fec41218d45eb4003bdf35d733d1329533ad923df18154df0be806948d7b75
def mask := 2^58-1

/-- The bits below position 58 are the inclusive prefix XORs. -/
def foldUp (n : Nat) : Nat :=
  let a := n ^^^ (n <<< 1)
  let b := a ^^^ (a <<< 2)
  let c := b ^^^ (b <<< 4)
  let d := c ^^^ (c <<< 8)
  let e := d ^^^ (d <<< 16)
  e ^^^ (e <<< 32)

def raw (s : Face) (b : Bool) : Nat :=
  ((foldUp s.any <<< 1) ^^^ (if b then mask else 0)) &&& mask
def next (s : Face) (b : Bool) : Face :=
  let h := raw s b
  ⟨h,h ||| s.high⟩
def wraps (s : Face) : Bool := !(foldUp s.any).testBit 57
def double (w : Nat) : Bool := (w >>> 29)==(w &&& (2^29-1))
def reduced (s : Face) : Bool := double s.high && double s.any

/-- Check both choices until every path leaves the 58-tick clock.
A reduced boundary, even at the very end, counts as a failure. -/
def dead : Nat → Face → Bool
  | 0,s => !reduced s && !wraps s
  | n+1,s => !reduced s && (!wraps s || (dead n (next s false) && dead n (next s true)))

/-- Check the surviving path, including every unused branch. -/
def track : Nat → Nat → Face → Bool
  | 0,_,s => decide (s=rotated)
  | n+1,w,s => !reduced s && wraps s && dead (590+n) (next s (!(w.testBit 0))) &&
      track n (w >>> 1) (next s (w.testBit 0))

end Rule30.LampStop.Carrier29.RailLock
