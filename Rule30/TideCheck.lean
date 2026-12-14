import Rule30.TideIndex

/-!
For each binary cylinder in the certificate, either the edge fires
a high NOR, or the next cylinder has strictly smaller rank. Only the
forced output bits enter the bound. At a missing bit we take the
maximum over both possible continuations.
-/
namespace Rule30.Tide.Rating

def child (a : Nat) := 2*(index a / 256)
def value (a : Nat) := index a % 256

def cap : Nat → Nat → Nat → Nat → Nat
  | 0,a,_,_ => value a
  | d+1,a,w,v =>
    let z := child a
    if z=0 then value a
    else if w=0 then max (cap d z 0 0) (cap d (z+1) 0 0)
    else cap d (z+(v.testBit 0).toNat) (w-1) (v >>> 1)

def push (b : Bool) (v : Nat) := (v <<< 1) ||| b.toNat

def update (u x : Nat) : Nat :=
  let v := push (ink (u+22)) (push (ink (u+32)) x)
  v ^^^ ((v >>> 1) ||| (v >>> 2))

def miss (u y : Nat) (i : Nat) : Nat → Nat
  | 0 => i
  | n+1 => if y.testBit i=ink (u+31+10*i) then miss u y (i+1) n else i

def enabled (u : Nat) := ink (u+32) && !ink u && ink (u+10)
def hit (u w x : Nat) := decide (3≤w) && enabled u && !x.testBit 1 && !x.testBit 2

def depth := 27

def validate (a u x w : Nat) :=
  let y := update u x
  let s := miss u y 0 w
  hit u w x || (decide (s<w) &&
     decide (cap depth ((u+31+10*s)%42) (w-(s+1)) (y >>> (s+1)) < value a))

def extend (x w : Nat) (b : Bool) :=
  (x % 2^w) ||| (b.toNat <<< w)

def check : Nat → Nat → Nat → Nat → Nat → Bool
  | 0,a,u,x,w => validate a u x w
  | d+1,a,u,x,w =>
    let z := child a
    if z=0 then validate a u x w
    else check d z u (extend x w false) (w+1) &&
      check d (z+1) u (extend x w true) (w+1)

set_option maxRecDepth 5000
set_option maxHeartbeats 8000000

theorem certified (u : Fin 42) :
    check depth u.val u.val (!ink u.val).toNat 1=true := by
  decide +revert +kernel

end Rule30.Tide.Rating
