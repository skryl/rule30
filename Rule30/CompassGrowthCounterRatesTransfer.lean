import Rule30.CompassGrowthCounterRatesBlocks

/-!
The script is prepared without either incoming bit. All Y groups
have the same physical timing for one-unit and three-unit deposits.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates

def odd (n : Nat) := decide (n%2=1)

def boot : Nat → List Pins
  | 0 => [keep]
  | n+1 => flip::boot n

def push : Nat → List Pins
  | 0 => [flip,flip]
  | n+1 => passes 4 ++ push n

def pull : Nat → List Pins
  | 0 => [flip,flip]
  | 1 => passes 3 ++ [flip]
  | n+2 => passes 7 ++ pull n

def start (x : Nat) (v : Bool) := config .send v x 0
def summit (x : Nat) (v : Bool) := config (group true) v 0 (rate v*x)

def destination (x n : Nat) (first v : Bool) :=
  if first && decide (n=0) then final v x else start (x+n/2) (v ^^ odd n)

variable (b : Bool) (x y : Nat)

theorem odd_succ : odd (y+1)= !odd y := by
  unfold odd
  apply Bool.eq_iff_iff.mpr
  simp
  omega

theorem startup : Path (config .boot b x y) (boot y) (start x (b ^^ odd y)) := by
  induction y generalizing b with
  | zero => cases b <;> exact .tick (by intro h;cases h) rfl rfl (.done _)
  | succ y ih =>
    rw [boot,odd_succ,show (b ^^ (!odd y))=((!b) ^^ odd y) by cases b <;> cases odd y <;> rfl]
    cases b <;> exact .tick (by intro h;cases h) rfl rfl (ih _)

theorem transfer :
    Path (config .send b x y) (push x) (config (group true) b 0 (y+rate b*x)) := by
  induction x generalizing y with
  | zero => rw [Nat.mul_zero,Nat.add_zero];exact turn b y
  | succ x ih =>
    rw [push,Nat.mul_succ,show y+(rate b*x+rate b)=y+rate b+rate b*x by omega]
    exact (sendOne b x y).append (ih _)

theorem full : Path (start x b) (push x) (summit x b) := by
  have e := transfer b x 0
  rw [Nat.zero_add] at e
  exact e

theorem returned (first : Bool) :
    Path (config (group first) b x (rate b*y)) (pull y) (destination x y first b) := by
  induction y using Nat.strongRecOn generalizing first x with
  | ind y ih =>
    match y with
    | 0 =>
      rw [Nat.mul_zero,pull]
      cases first
      · cases b <;> exact evenExit _ _
      exact emptyExit b x
    | 1 =>
      have a := takeOne b x 0 first
      rw [Nat.mul_zero] at a
      cases first <;> cases b <;> exact a.append (oddExit _ _)
    | y+2 =>
      have e : destination x (y+2) first b=destination (x+1) y false b := by
        rw [destination,destination,odd,odd,show (y+2)%2=y%2 by omega]
        simp
        congr 1
        omega
      rw [pull,e]
      exact (takeOne b x (y+1) first).append
        ((payOne b x y).append (ih y (by omega) (x+1) false))

theorem empty : Path (summit 0 b) (pull 0) (final b 0) := returned b 0 0 true

theorem half (a : 0<x) : Path (summit x b) (pull x) (start (x/2) (b ^^ odd x)) := by
  have f := returned b 0 x true
  rw [destination,if_neg (by simp [Nat.ne_of_gt a]),Nat.zero_add] at f
  exact f

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates
