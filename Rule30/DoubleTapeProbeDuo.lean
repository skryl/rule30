import Rule30.DoubleTapeProbeMirrorBudget
import Rule30.TwoMachine

/-! Two independent magnitudes on a single row. The first field
has capacity R=8·2^k, the second S=2^l. The physical phase is
X+R·Y, in a circle of size C=R·S. Both zero tests use measured
events from one calibration interval and the following pass. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe.Distance.Wheel.Bank.Counter.Drive.Octet.Mirror.Duo
set_option Elab.async false

structure Store where
  mem : Memory
  k : Nat
  l : Nat

def size (s : Store) := s.k+s.l
def base (s : Store) := radix s.k
def height (s : Store) := 2^s.l
def capacity (s : Store) := radix (size s)
def isXZero (s : Store) := test s.mem s.k
def isYZero (s : Store) :=
  let d := wait s.mem (size s)
  if pin s.mem then decide (d=0 ∨ capacity s<d+base s) else decide (d<base s)

structure Holds (s : Store) (x y : Nat) : Prop where
  valid : Valid s.mem
  small : x<base s
  short : y<height s
  total : value s.mem (size s)=x+base s*y

variable {z : Memory} {s : Store} {x y : Nat}

theorem blocks (k l : Nat) : radix (k+l)=radix k*2^l := by
  rw [radix,radix,Nat.pow_add,Nat.mul_assoc]

theorem capacity.eq (s : Store) : capacity s=base s*height s := blocks ..

theorem base.min (s : Store) : 8≤base s := radix.min _

theorem base.le (s : Store) : base s≤capacity s := by
  rw [capacity.eq]
  exact Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)

theorem truncate (h : Valid z) (k l : Nat) : value z (k+l)%radix k=value z k := by
  induction l with
  | zero => exact Nat.mod_eq_of_lt (value.lt z k)
  | succ l ih =>
    rw [←Nat.add_assoc,h.digit (k+l),blocks k l,Nat.mul_assoc,Nat.add_mul_mod_self_left]
    exact ih

theorem Holds.low (h : Holds s x y) : value s.mem s.k=x := by
  have e := truncate h.valid s.k s.l
  change value s.mem (size s)%base s=_ at e
  rw [h.total,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h.small] at e
  exact e.symm

theorem Holds.xzero (h : Holds s x y) : isXZero s=true ↔ x=0 := by
  rw [isXZero,h.valid.zero,h.low]

theorem race (s : Store) : isYZero s=true ↔ value s.mem (size s)<base s := by
  have l : wait s.mem (size s)<capacity s := wait.lt ..
  have b := base.min s
  rw [isYZero,value,reflect]
  change _ ↔ (if pin s.mem then if wait s.mem (size s)=0 then 0
    else capacity s-wait s.mem (size s) else wait s.mem (size s))<base s
  cases pin s.mem <;> simp <;> first | omega | split <;> omega

theorem Holds.yzero (h : Holds s x y) : isYZero s=true ↔ y=0 := by
  rw [race,h.total]
  constructor
  · intro l
    by_cases e : y=0
    · exact e
    have := Nat.le_mul_of_pos_right (base s) (by omega : 0<y)
    omega
  intro e
  rw [e,Nat.mul_zero,Nat.add_zero]
  exact h.small

theorem fits (s : Store) (l : x<base s) (u : y<height s) :
    x+base s*y<capacity s := by
  have e := Nat.mul_le_mul_left (base s) u
  rw [Nat.mul_succ] at e
  rw [capacity.eq]
  omega

def load (k l x y : Nat) := Store.mk (Mirror.start (x+radix k*y)) k l

theorem load.ready {k l : Nat} (a : x<radix k) (b : y<2^l) : Holds (load k l x y) x y :=
  ⟨start.valid _,a,b,start.value (fits (load k l x y) a b)⟩

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe.Distance.Wheel.Bank.Counter.Drive.Octet.Mirror.Duo
