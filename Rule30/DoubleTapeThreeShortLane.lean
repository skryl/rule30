import Rule30.DoubleTapeThreePairClock

/-! Parallel checking of ternary maps for both counter flags. One bit
position represents one dispatch table. At a fixed position the key reads
X or Y, independently of both the other flag and the circulating trit. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Short
open Rule30.Two
set_option Elab.async false

abbrev count := 6561
def mask := 2^count-1
def inv (n : Nat) := mask ^^^ n

structure Lane where
  one : Nat
  two : Nat
  deriving DecidableEq

variable {i : Nat}

def Lane.read (w : Lane) (i : Nat) : State :=
  if w.one.testBit i then 1 else if w.two.testBit i then 2 else 0

def Lane.start (q : State) : Lane :=
  ⟨if q=1 then mask else 0,if q=2 then mask else 0⟩

def Lane.step (k w : Lane) : Lane :=
  let kp := k.one ||| k.two
  let kz := inv kp
  let kb := inv k.one &&& k.two
  let wz := inv (w.one ||| w.two)
  let wb := inv w.one &&& w.two
  ⟨(kz &&& wz) ||| (kp &&& w.one) ||| (kb &&& wb),
    (kz &&& w.one) ||| (kp &&& wz)⟩

theorem filled (hi : i<count) : mask.testBit i=true := by
  rw [mask,Nat.testBit_two_pow_sub_one,decide_eq_true hi]

theorem neg (n : Nat) (hi : i<count) : (inv n).testBit i=(!n.testBit i) := by
  simp [inv,filled hi]

theorem Lane.initial (q : State) (hi : i<count) : (start q).read i=q := by
  rcases (show ∀ v : State, v=0 ∨ v=1 ∨ v=2 by decide) q with rfl|rfl|rfl <;>
    simp [start,read,filled hi]

theorem Lane.transition (k w : Lane) (hi : i<count) :
    (step k w).read i=next (k.read i) (w.read i) := by
  simp only [read,step,Nat.testBit_and,Nat.testBit_or,neg _ hi]
  cases k.one.testBit i <;> cases k.two.testBit i <;>
    cases w.one.testBit i <;> cases w.two.testBit i <;> rfl

/-- Each bit in axis selects one of X and Y for the entire operation. -/
structure Op where
  axis : Nat
  low : Lane
  high : Lane

def Op.flag (o : Op) (i : Nat) (x y : Bool) := if o.axis.testBit i then y else x

def Op.key (o : Op) (i : Nat) (x y : Bool) : Key :=
  if o.flag i x y then o.high.read i else o.low.read i

def Op.select (o : Op) (x y : Bool) :=
  (if x then inv o.axis else 0) ||| (if y then o.axis else 0)

def Op.get (o : Op) (x y : Bool) : Lane :=
  let k := o.select x y
  let via (a b : Nat) := (inv k &&& a) ||| (k &&& b)
  ⟨via o.low.one o.high.one,via o.low.two o.high.two⟩

theorem Op.physical (o : Op) (x y : Bool) (hi : i<count) :
    (o.get x y).read i=o.key i x y := by
  have f : (o.select x y).testBit i=o.flag i x y := by
    cases x <;> cases y <;> simp [select,flag,neg _ hi]
  simp only [get,Lane.read,key,Nat.testBit_or,Nat.testBit_and,neg _ hi,f]
  cases o.flag i x y <;> simp

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Short
