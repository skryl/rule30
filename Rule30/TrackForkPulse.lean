import Rule30.TrackBrakeCarrier

/-! A final pair of twenty-tick transfers. One configuration bit
chooses the one-letter or the two-letter payload for rule five.
A separate routing bit is the structural odd-position selector. -/
namespace Rule30.TrackFork
open TrackBrake
set_option Elab.async false
set_option maxRecDepth 8000
set_option maxHeartbeats 2500000

abbrev Pins := Bool × Bool × Bool × Bool × Bool

def pins (x : Row) (j : Int) : Pins := (x (j+3),x (j+31),x (j+39),x (j+11),x (j+32))
def observe (x : Row) (j : Int) (t : Nat) := pins (run x t) (j-t)
def single (b p : Bool) : Pins := (b,b && !p,b && p,false,false)
def write (b e : Bool) : Pins := (b,false,b,b && e,false)
def result (b e q : Bool) : Pins := (b && q,b && q,false,false,b && q && e)

def mask (e q : Bool) : Nat :=
  if e then (if q then 0x27d1b6ba8e746ff5 else 0x27d1b6809b57e1f9)
  else if q then 0 else 0x306cccc4e8

def stack (b e q : Bool) := (state b false <<< 80) ||| mask e q

def row (u : Nat) := digit u
def peek (u : Nat) := pins (row u) 80

theorem tables (b e q : Bool) :
    peek (iterate (stack b e q) 20 % 2^120)=write b e ∧
    peek (iterate (stack b e q) 40 % 2^120)=result b e q := by
  decide +revert +kernel

theorem common (b e : Bool) :
    iterate (stack b e false) 20 >>> 80 = iterate (stack b e true) 20 >>> 80 := by
  decide +revert +kernel

theorem active {x : Row} {b p : Bool} (h : Holds x 40 (state b p)) :
    pins x 0=single b p := by
  rw [pins,h _ (by decide),h _ (by decide),h _ (by decide),h _ (by decide),h _ (by decide)]
  cases b <;> cases p <;> rfl

theorem dormant {x : Row} {p : Bool} (h : Holds (back x) 56 (off p)) :
    pins x 0=single false p := by
  have a : pins x 0=pins (back x) 16 := rfl
  rw [a,pins,h _ (by decide),h _ (by decide),h _ (by decide),h _ (by decide),h _ (by decide)]
  cases p <;> rfl

theorem repeat20 (p : Bool) : iterate (off p) 20 % 2^56 = off (!p) := by
  decide +revert +kernel

theorem bridge (x : Row) (j : Int) (t : Nat) :
    observe x j t=pins (view x t) j := by
  unfold observe pins view
  have h (n : Int) : j-t+n=j+n-t := by omega
  simp only [h]

theorem carry {x : Row} {u : Nat} (h : Holds x 120 u) (t : Nat) :
    pins (view x t) 80=peek (iterate u t % 2^120) := by
  have g := h.after t
  rw [pins,g _ (by decide),g _ (by decide),g _ (by decide),g _ (by decide),g _ (by decide)]
  rfl

end Rule30.TrackFork
