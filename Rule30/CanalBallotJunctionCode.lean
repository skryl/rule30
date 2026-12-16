import Rule30.CanalBallotJunctionFacts

/-! A fixed substrate on the natural medium. Input sites one and two
vary independently. The late controls admit all four masks. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Ballot.Junction
open Gate (alter toward)
set_option Elab.async false

def stock : Nat :=
  0x2381e908475a6117ce74a5d9d839cbde2726273c21bcfdbce3394382439ae7b263f2751c4fda0fcad37825883d2e863e6e20e18
def data (p q : Bool) := stock+bits (!p) q false
def bank (p q : Bool) := 0xb43a3761b3+(data p q <<< 41)
def first (p q : Bool) := Gate.advance 14 12 (bank p q)
def leading (p q e : Bool) := alter (first p q) 33 e
def second (p q e : Bool) := Gate.advance 19 26 (leading p q e)
def pivot (p q e u : Bool) := alter (second p q e) 25 u
def third (p q e u : Bool) := Gate.advance 20 45 (pivot p q e u)
def tail (p q e u v : Bool) := alter (third p q e u) 18 v

def west (x z : Nat) := Plan.Packed.join 1 41 x z
def ready (z : Nat) := west 0x1a6117ce74a (west 0x11c0f48423a (west 0xf3f95bdee6 z))

def more (p q : Bool) := signal (!p) q false
def result (p q e u v : Bool) := ((more p q ^^ e) ^^ u) ^^ v
def allowed (e u v : Bool) := !e || (!u && !v)

def check (p q e u v : Bool) : Bool :=
  let z := tail p q e u v
  if !allowed e u v then true
  else if result p q e u v then
    inspect sends 76 65 z &&
    inspect (fun _ a => a%2^55==0x6f26a341940adb) 463 68 (ready z)
  else inspect sleeps 301 65 z

set_option maxRecDepth 8400
set_option maxHeartbeats 18000000

theorem stageOne : ∀ p q : Bool,
    toward 14 12 (bank p q) (first p q)=true ∧
    first p q%2^34=line (more p q) := by decide +kernel
theorem stageTwo : ∀ p q e : Bool,
    toward 19 26 (leading p q e) (second p q e)=true ∧
    second p q e%2^26=start (more p q ^^ e) := by decide +kernel
theorem stageThree : ∀ p q e u : Bool,
    toward 20 45 (pivot p q e u) (third p q e u)=true ∧
    third p q e u%2^19=next ((more p q ^^ e) ^^ u) := by decide +kernel

theorem checked (p q e u v : Bool) : check p q e u v=true := by
  cases p <;> cases q <;> cases e <;> cases u <;> cases v <;> decide +kernel

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Ballot.Junction
