import Rule30.ForwardBeat

/-!
The pilot rounds down and the witness rounds up. This permits
a first physical encounter at the very end of a long leg. The
alarm listens only for the witness at physical site zero.
-/
namespace Rule30.ForwardWitness
open Rotor.Front.Pair.Compass
open Queue (budget)
open ForwardRhythm (width unit eight)
open ForwardLocal (less rate)

def pilot (x : Int) := x/512
def site (y : Int) := (y+511)/512

def flash (y : Int) (pair : Bool × Bool) := site y=0 ∧ pair≠ForwardBeat.clear

inductive Mode
  | free
  | together
  | low
  | lift
  deriving DecidableEq, Repr

def a (m : Mode) (w : Int) := if m=.free then 0 else w
def b (m : Mode) (w : Int) :=
  match m with
  | .free | .together => w
  | .low => 0
  | .lift => 1

def hold (m : Mode) (t : Nat) := if m=.low ∧ 0<t then Mode.lift else m

def turn (m : Mode) := if m=.free then Mode.together else Mode.free

def whole (w : Int) := w%512=0

theorem speed (y v : Int) (l : -512≤v) (u : v≤512) :
    -1≤site (y+v)-site y ∧ site (y+v)-site y≤1 ∧ 0≤y%512 ∧ y%512<512 := by
  unfold site
  omega

theorem atZero (y : Int) (h : 0≤y) : site y=0 ↔ y=0 := by
  unfold site
  omega

theorem aligned (d n : Nat) : whole (width d (n+1)) := by
  unfold whole
  rw [width,eight,rate]
  unfold budget
  rw [show Tally.period d*2^4*unit n=16*(Tally.period d*unit n) by
    rw [show 2^4=16 from rfl];ac_rfl]
  omega

theorem positive (d n : Nat) : 0<width d n := by
  have t := less d (show 0<unit n from Nat.two_pow_pos _)
  rw [budget,Nat.mul_zero] at t
  unfold width
  omega

theorem prepare (m : Mode) (w : Int) (h : 0<w) (k : Nat) :
    a (hold m (k+1)) w=a m w ∧
    0≤b (hold m (k+1)) w-b (hold m k) w ∧ b (hold m (k+1)) w-b (hold m k) w≤1 ∧
    0<site (b (hold m (k+1)) w) := by
  cases m <;> cases k <;> simp [a,b,hold,site] <;> omega

theorem prelude (t : Nat) (h : 0<t) : 0<site (8*t) := by unfold site;omega

theorem setup (d : Nat) : 8*(budget d 1:Int)=b .free (width d 0) ∧ 0=a .free (width d 0) :=
  ⟨rfl,rfl⟩

end Rule30.ForwardWitness
