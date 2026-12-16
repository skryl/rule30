import Rule30.CanalBallotTrainFacts

/-! Three consecutive one-cell substitutions, now with all eight
settings on either history. The two columns below are determined
by the incoming state, never by the desired outcome. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Ballot.Three

def firstWidth (p : Bool) := if p then 120 else 144
def secondWidth (p : Bool) := if p then 98 else 119
def thirdWidth (p : Bool) := if p then 89 else 109

def first (p : Bool) : Nat :=
  if p then Train.west100 else 0x36f38ce50e090e6b9ec98fc9d4713f683f2b4d

def second (p u : Bool) : Nat :=
  if p then
    if u then 0xc392327a7acfd437f2dede719c else 0x1ffcc4e0996f6eb69fd4de719c
  else
    if u then 0x12ec65088fa61cf730734a9fd4de719c else 0x12ecec1ce5ef1393139e10de7ede719c

def third (p u v : Bool) : Nat :=
  if p then
    if u then
      if v then 0x1b383d056eada7be90b5329c else 0x1b383d056ead95dd8491329c
    else
      if v then 0x44cca880ffdf9fec3491329c else 0x44cca880ffdfb8477435329c
  else
    if u then
      if v then 0x62697b3fde4bd33cbd2cc3491329c else 0x62697b3fde4bd33cbefe77435329c
    else
      if v then 0x79b88bc5968746ec3586917b5329c else 0x79b88bc5968746ec367964b51329c

def band (f z j : Nat) (u : Bool) : Stage :=
  let x := z ^^^ (u.toNat <<< j)
  ⟨f,x%2^f,[x>>>f]⟩

def answer (p u v w : Bool) := ((p ^^ u) ^^ v) ^^ w

def filled (p u v w : Bool) := p || u || v || w

def wait (p u v : Bool) :=
  if p then
    if u then (if v then 85 else 202) else (if v then 176 else 163)
  else
    if u then (if v then 176 else 267) else 85

def test (p u v w : Bool) :=
  let z := band (thirdWidth p) (third p u v) 18 w
  if answer p u v w then Screen.check 16 (· == 0xadb) 76 156 z
  else if filled p u v w then Screen.check 11 (· == 0x1a7) (wait p u v) 156 z
  else true

set_option maxRecDepth 7600
set_option maxHeartbeats 16000000
set_option Elab.async false

theorem front : ∀p u : Bool,
    Screen.check (secondWidth p+6) (· == second p u) 62 74
      (band (firstWidth p) (first p) 49 u)=true := by decide +kernel

theorem relay : ∀p u v : Bool,
    Screen.check (thirdWidth p+6) (· == third p u v) 20 136
      (band (secondWidth p) (second p u) 25 v)=true := by decide +kernel

theorem finish (p u v w : Bool) : test p u v w=true := by
  cases p <;> cases u <;> cases v <;> cases w <;> decide +kernel

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Ballot.Three
