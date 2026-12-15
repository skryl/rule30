import Rule30.WatchHeadCanalWall

/-! Bit-parallel reconstruction between two observed columns of Canal.
Each lane supplies a possible value of the western neighbor at each
low of the eastern clock. No assumption on hidden neighbors. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Between

set_option maxRecDepth 4096
set_option exponentiation.threshold 65536
def mask (n : Nat) : Nat := 2^(2^n)-1
def stripe (i : Nat) : Nat → Nat
  | 0 => 0
  | n+1 =>
    let v := stripe i n
    v ||| ((if i=n then mask n else v) <<< (2^n))

def spot (k : Nat) := 13*(k/5)+[0,3,5,10,11][k%5]!
def index (t : Nat) := 5*(t/13)+[0,0,0,1,0,2,0,0,0,0,3,4,0][t%13]!

def all (b : Bool) := if b then mask 16 else 0
def neighbor (t : Nat) :=
  if clock t then all (!(clock (t+1))) else stripe (index t) 16

def combine (a b c : List Nat) : List Nat :=
  List.zipWith (· ^^^ ·) a (List.zipWith (· ||| ·) b c)

def tri : Nat → List Nat × List Nat
  | 0 => (List.ofFn fun i : Fin 40 => all (clock i.val),List.ofFn fun i : Fin 40 => neighbor i.val)
  | i+1 =>
    let p := tri i
    (p.2,combine p.2.tail p.2 p.1)

def panel : Nat → List Nat
  | 0 => List.ofFn fun i : Fin 40 => (tri i.val).2.headD 0
  | t+1 =>
    let p := panel t
    combine (p.tail ++ [all (clock (t+1))]) p (all (clock t)::p)

def conflicts : Nat → Nat
  | 0 => 0
  | t+1 => conflicts t |||
    (if clock t then ((panel t).headD 0 ^^^ all (!(clock (t+1)))) else 0)

def drift : Nat → Nat
  | 0 => 0
  | i+1 => drift i ||| ((panel 12)[i]! ^^^ all (ground 12 (i+1)))

set_option maxHeartbeats 2000000 in
theorem certify : (drift 40 &&& (mask 16 ^^^ conflicts 65))=0 := by
  decide +kernel

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Between
