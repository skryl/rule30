import Rule30.FlareBobbinTwoAnswer

/-! Write position selects a fixed support and the locations of two one-hot banks. Each bank reads one residue independently. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Bobbin.Two

open ForwardLoom.Bobbin.Fifo (Digit Tape scan turns drains)
open Pulse (Word)
set_option Elab.async false
variable {s : Memory} {n t i : Nat}

open Fast (Clock Top)
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

def origin (q : Digit) := [84,63,86,87,88][q.val]!

def support (q : Digit) :=
  [2^84+0x107ad99e78,0x98c80026fad99e78,2^86+0x107ad99e78,
    2^87+0x873ad99e78,2^88+0x107ad99e78][q.val]!

def firstBank (q : Digit) :=
  [[48,44,49,39,38],[39,40,48,38,36],[50,40,37,42,43],
    [41,38,43,45,44],[48,40,41,37,43]][q.val]!

def secondBank (q : Digit) :=
  [[40,41,43,37,42],[43,47,50,44,35],[51,44,45,48,41],
    [42,36,31,48,40],[44,50,51,45,49]][q.val]!

def pin (q : Digit) (b : Bool) (r : Digit) :=
  (if b then secondBank q else firstBank q)[r.val]!

def liftPin (q : Digit) (b : Bool) : Option Digit → Nat
  | none => 0
  | some r => 2^pin q b r

def stock (q : Digit) (w : Tape) :=
  support q ||| liftPin q false w[0]? ||| liftPin q true w[1]?

def fuel (q : Digit) (j : Item) := stock q (data j)
def board (n : Nat) (q : Digit) (j : Item) := Rounds.install n (fuel q j)
def code (n : Nat) := Rounds.code n (fun w =>
  let s := scan 0 w
  stock s.write s.ones)

theorem place (n : Nat) (w : Word) (h : (scan 0 w).ones.length≤2) :
    let s := scan 0 w
    (code n).row w=board n s.write (idOf s.ones) := by
  dsimp only
  rw [board,fuel,complete _ h]
  exact Rounds.encoded ..

variable (n : Nat) (q : Digit) (j : Item)

theorem top : Top (board n q j) (site n) (fuel q j) := Rounds.initial n _

private theorem checked : ∀ p : Digit,∀ j : Item, (fuel p j)%2^30=launchKey := by
  decide +kernel

theorem socket : Socket (board n q j) (site n) :=
  ⟨Rounds.base n _,(Rounds.packed (top n q j) _).trans (checked q j)⟩

private theorem small : ∀ q : Digit,∀ j : Item,fuel q j<2^89 := by decide +kernel

def clock : Clock := Rounds.clock n (fuel q j) 0 89 (age 0 (init q j))
  ((top n q j).returns (k:=89) (by
    rw [Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow,Nat.div_eq_of_lt (small q j)]
    have v : ∀ q : Digit,∀ j : Item,
        Watched.Control.Motion.Vault.Ray.walk (fuel q j) 1<2^89 := by decide +kernel
    exact Nat.div_eq_of_lt (v q j)))

theorem physical (t : Nat) (i : Int) :
    (clock n q j).row t i=run (board n q j) t (i+↑t) := by
  change Ruler.frame (board n q j) (1*t) i=_
  rw [Nat.one_mul]
  rfl

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Bobbin.Two
