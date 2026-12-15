import Rule30.DoubleRelayRate

/-!
A linear clock for successive binary digits. At group count w the
height is 2w. An even round uses w/2 division passes and w/2
return passes. An odd round uses w individual group passes and
one pass to restore the first unit on the occupied side.
-/
namespace Rule30.Two.RelayBits
open RelayAlt (odd)

def up (x y : Nat) := x+2*(x-y)
def gap (x y : Nat) := max x y-min x y
def span (d : Nat) := 3*d
def slots (x y : Nat) := max (up x y) (up y x)

theorem low (x y : Nat) : min (up x y) (up y x)=min x y := by unfold up;omega

theorem upper (x y : Nat) : slots x y=min x y+span (gap x y) := by
  unfold slots up span gap;omega

theorem inverse (x y : Nat) : min (up x y) (up y x)+(up x y-up y x)/3=x := by
  unfold up;omega

inductive Prefix : Nat → Nat → Prop
  | first {d} (h : 0<d) : Prefix d d
  | deeper {d w} (h : Prefix (d/2) w) : Prefix d w

variable {d w h : Nat}

theorem Prefix.bounds (p : Prefix d w) : 0<w ∧ w≤d := by
  induction p <;> omega

theorem Prefix.child (p : Prefix d w) (l : 2≤w) : Prefix d (w/2) := by
  induction p with
  | first => exact .deeper (.first (by omega))
  | deeper _ ih => exact .deeper (ih l)

def number (h d : Nat) : Nat :=
  if d=0 ∨ 2*(d/2)<h then d else number h (d/2)
termination_by d
decreasing_by omega

theorem Prefix.read (p : Prefix d w) (l : 2*(w/2)<h) (u : h≤2*w) :
    number h d=w := by
  induction p with
  | first => rw [number,if_pos (Or.inr l)]
  | deeper p ih =>
    have := p.bounds
    rw [number,if_neg (by omega)];exact ih l u

def parity (d : Nat) : Bool :=
  if d<2 then false else odd d ^^ parity (d/2)
termination_by d
decreasing_by omega

theorem even (k : Nat) : parity (2*k)=parity k := by
  cases k
  · rfl
  rw [parity,if_neg (by omega),odd,decide_eq_false (by omega),Bool.false_xor]
  congr 1;omega

theorem unequal (k : Nat) (h : 0<k) : parity (2*k+1)=(!parity k) := by
  rw [parity,if_neg (by omega),odd,decide_eq_true (by omega),Bool.true_xor]
  congr 2;omega

theorem one : parity 1=false := by rw [parity,if_pos (by decide)]

inductive Stage
  | pair (x y : Nat)
  | collect (r u : Nat)
  | beginE (k : Nat)
  | beginO (k : Nat)
  | scanE (r u : Nat)
  | scanO (r u : Nat)
  | second (r u : Nat)
  | restore (k : Nat)
  | back (r u : Nat)
  | done
  deriving DecidableEq, Repr

namespace Stage

def magnitude : Stage → Nat
  | .pair x y => gap x y
  | .collect r u => r+u+2
  | .beginE k | .restore k => 2*(k+1)
  | .beginO k => 2*k+1
  | .scanE r u | .back r u => 2*(r+u+2)
  | .scanO r u => 2*(r+u+1)+1
  | .second r u => 2*(r+u)+1
  | .done => 0

def Legal (d : Nat) : Stage → Prop
  | .pair x y => gap x y=d
  | .collect r u => r+u+2=d
  | .done => 0<d
  | a => Prefix d a.magnitude

def left : Stage → Nat
  | .pair x y => slots x y
  | .collect r u => 2*(r+u+2)+r+1
  | .beginE k => 4*(k+1)
  | .beginO k => 4*k+2
  | .scanE r u => 3*(r+u+2)+r+1
  | .scanO r u => 2*(r+u+1)+2+2*r
  | .second r u => 2*(r+u)+1+2*r
  | .restore k => 3*(k+1)
  | .back r u => 2*(r+u+2)+r+1
  | .done => 0

def entry (w : Nat) := if w%2=1 then beginO (w/2) else beginE (w/2-1)

theorem entry_size (w : Nat) (h : 0<w) : (entry w).left=2*w := by
  unfold entry;split <;> rw [left] <;> omega

theorem entry_group (w : Nat) (h : 0<w) : (entry w).magnitude=w := by
  unfold entry;split <;> rw [magnitude] <;> omega

theorem entry_valid (p : Prefix d w) : Legal d (entry w) := by
  have h := p.bounds
  have e : Legal d (entry w)=Prefix d (entry w).magnitude := by unfold entry;split <;> rfl
  rw [e,entry_group _ h.1];exact p

def next : Stage → Stage
  | .pair (x+1) (y+1) => .pair x y
  | .pair 0 y => if y=1 then .beginO 0 else .collect (y-2) 0
  | .pair x 0 => if x=1 then .beginO 0 else .collect (x-2) 0
  | .collect 0 u => entry (u+2)
  | .collect (r+1) u => .collect r (u+1)
  | .beginE 0 => .restore 0
  | .beginE (k+1) => .scanE k 0
  | .beginO k => .second k 0
  | .scanE 0 u => .restore (u+1)
  | .scanE (r+1) u => .scanE r (u+1)
  | .scanO r u => .second r (u+1)
  | .second 0 0 => .done
  | .second 0 (u+1) => entry (u+1)
  | .second (r+1) u => .scanO r u
  | .restore 0 => .beginO 0
  | .restore (k+1) => .back k 0
  | .back 0 u => entry (u+2)
  | .back (r+1) u => .back r (u+1)
  | .done => .done

def raw (d : Nat) : Stage → Ferry.Job
  | .pair x y => .pair (up x y) (up y x)
  | a => .send a.left (span d-a.left)

def locate (d h : Nat) :=
  let w := number h d
  let k := w/2
  if h=0 then done
  else if 2*d<h then collect (h-2*d-1) (3*d-h-1)
  else if h=2*w then entry w
  else if w%2=0 then
    if 3*k<h then scanE (h-3*k-1) (4*k-h-1)
    else if h=3*k then restore (k-1)
    else back (h-2*k-1) (3*k-h-1)
  else if h%2=0 then scanO ((h-2*k-2)/2) ((4*k+2-h)/2-1)
  else second ((h-2*k-1)/2) ((4*k+1-h)/2)

def decode : Ferry.Job → Stage
  | .pair x y => pair (min x y+(x-y)/3) (min y x+(y-x)/3)
  | .send h p => locate ((h+p)/3) h

end Stage
end Rule30.Two.RelayBits
