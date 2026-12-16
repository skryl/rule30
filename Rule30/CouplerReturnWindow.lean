import Rule30.CouplerReturnPin

/-! Calibrate a common width-dependent threshold once for both
inputs. The per-tape operation is the first eligible full clearance.
No separate bit is passed to that operation. -/
namespace Rule30.Coupler.Return
open HiddenTile.Ivy.Fifo (Word line)
open DoubleRelay.Bobbin
open Weave (Machine Stops)
open Track (machine thin)
set_option maxHeartbeats 470000
set_option exponentiation.threshold 640
set_option maxRecDepth 10000
set_option Elab.async false

variable {P w : Word} {q h : Nat} {b : Bool}
open Rotor.Front.Pair.Compass
open Queue.Flare.Focus.Path (state live)
open Weave (clock)
open Queue (Panel panel launch body install)

def late (n x : Nat) := 66*n+66+x+33*(x%2)
def floor (n x y : Nat) :=
  if ((y+33-x)%33)%2=0 then late n x-32 else late n x
def first (l r : Nat) := l+(r+33-l%33)%33

theorem locates (l r : Nat) (h : r<33) :
    l≤first l r ∧ first l r<l+33 ∧ first l r%33=r := by
  unfold first
  omega

theorem unambiguous (l r k : Nat) (a : l≤k) (b : k<l+33) (c : k%33=r) :
    first l r=k := by
  obtain ⟨u,v,t⟩ := locates l r (by omega)
  omega

theorem parity (n x y : Nat) (l : x<33) (h : y<33) (u : x≠y) :
    n<floor n x y ∧ first (floor n x y) x%2=0 ∧ first (floor n x y) y%2=1 := by
  let a := late n x
  let d := (y+33-x)%33
  have e : a%2=0 ∧ a%33=x ∧ n+32<a := by unfold a late;omega
  have p : 0<d ∧ d<33 ∧ (a+d)%33=y := by unfold d;omega
  change n<(if d%2=0 then a-32 else a) ∧ _
  by_cases g : d%2=0
  · have z : floor n x y=a-32 := if_pos g
    rw [if_pos g,z,unambiguous (a-32) x a (by omega) (by omega) e.2.1,
      unambiguous (a-32) y (a+d-33) (by omega) (by omega) (by omega)]
    omega
  have z : floor n x y=a := if_neg g
  rw [if_neg g,z,unambiguous a x a (by omega) (by omega) e.2.1,
    unambiguous a y (a+d) (by omega) (by omega) p.2.2]
  omega

def bound (q : Nat) := 2^(96*q+160)
def phase (P : Word) (q h : Nat) (b : Bool) :=
  residue (power P) (rank q h) (initialAge q h b)
def start (P : Word) (q h : Nat) :=
  floor (bound q) (phase P q h false) (phase P q h true)
def multiple (P : Word) (q h : Nat) (w : Word) :=
  first (start P q h) (residue (power P) (rank q h) (age w))
def duration (P : Word) (q h : Nat) (w : Word) :=
  2^(rank q h)*multiple P q h w-age w

theorem prepared (P : Word) (q h : Nat) :
    bound q<start P q h ∧ multiple P q h (seed q h false)%2=0 ∧
    multiple P q h (seed q h true)%2=1 :=
  parity (bound q) (phase P q h false) (phase P q h true)
    (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (diff _ _ _ _ (separation q h))

theorem chosen (P : Word) (q h : Nat) (b : Bool) :
    multiple P q h (seed q h b)%2=b.toNat := by
  cases b
  · exact (prepared P q h).2.1
  exact (prepared P q h).2.2

end Rule30.Coupler.Return
