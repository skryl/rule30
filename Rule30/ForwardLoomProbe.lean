import Rule30.ForwardLoomSeamScope
import Rule30.WatchRayHead

/-! A fixed-site physical comparison of two possible eastern words.
A common western half-row turns the first distinguishing effective
symbol on a right-moving ray into a missed beat at the origin. -/
namespace Rule30.ForwardLoom.Probe
open Watched Watched.Control
open Motion.Vault.Ray (readout)

abbrev Bits := List Bool

def endClock (i : Nat) := decide (i%2=0)
def settle : Rail := endClock

def prepare (p : Rail) (c d : Bool) : Rail := fun i => (pairs p (c,d) i).1

def arm : Bits → Nat → Rail → Rail
  | [],_,p => p
  | c::w,x,p => prepare (arm w (tick c x) p) c (x.testBit 0)

def board (cs : Bits) (x : Nat) (p : Rail) := build (arm cs x p) x

def Split (x y r : Nat) :=
  (∀u<r,readout x u=readout y u) ∧ readout x r≠readout y r

def extra (x y r : Nat) := decide ((readout x r).1=(readout y r).1)
def start (r : Nat) (b : Bool) := r+b.toNat
def stop (r : Nat) (b : Bool) := 2*r+b.toNat
def atSite (x : Nat) (r : Nat) := run (build (fun _ => false) x) r r

def course : Nat → Nat → Bits
  | 0,_ => [false]
  | r+1,x =>
    let c := atSite x (r+1)
    c::true::course r (tick true (tick c x))

def route (r : Nat) (b : Bool) (x : Nat) : Bits :=
  if b then true::course r (tick true x) else course r x

def west (x y r : Nat) := arm (route r (extra x y r) x) x settle
def source (x y r : Nat) := build (west x y r) x
def second (x y r : Nat) := build (west x y r) y

theorem course_length (r x : Nat) : (course r x).length=2*r+1 := by
  induction r generalizing x with
  | zero => rfl
  | succ r ih =>
    rw [course,List.length_cons,List.length_cons,ih]
    omega

theorem route_length (r x : Nat) (b : Bool) :
    (route r b x).length=stop r b+1 := by
  cases b <;> simp [route,course_length,stop]

end Rule30.ForwardLoom.Probe
