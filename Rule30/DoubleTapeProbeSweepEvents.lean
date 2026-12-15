import Rule30.DoubleTapeProbeSweepListen

/-! One enlarged zero date suffices. Its residue modulo R tests X,
its residue modulo C tests Y, and its position in the first or
second half identifies the additional high bit. These are
temporary timing variables for the observer. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe.Distance.Wheel.Bank.Counter.Drive.Octet.Mirror.Duo.Sweep
set_option Elab.async false

def measure (s : Store) (z : Memory) := listen z (size s+1)
def lowZero (s : Store) (q : Nat) := decide (q%base s=0)
def highZero (s : Store) (q : Nat) :=
  let d := q%capacity s
  decide (d=0 ∨ capacity s<d+base s)
def overflow (s : Store) (q : Nat) := decide (0<q ∧ q≤capacity s)
def insert (s : Store) (q : Nat) :=
  2*capacity s+q+(2*(capacity s-q%capacity s)-base s)
def extend (s : Store) (q : Nat) :=
  (if overflow s q then 3*capacity s else 2*capacity s)+capacity s

variable {z : Memory} {k w : Nat}

theorem narrow (l : k≤w) (e : test z w=true) : test z k=true := by
  induction w with
  | zero => rwa [Nat.eq_zero_of_le_zero l]
  | succ w ih =>
    by_cases q : k=w+1
    · rwa [q]
    exact ih (by omega) (Bool.and_eq_true _ _ |>.mp e).1

theorem reduced (h : Valid z) (l : k≤w) : wait z w%radix k=wait z k :=
  (h.clock ..).mp (narrow l (h.arrive w))

theorem measure.low (a : Origin z) (s : Store) :
    lowZero s (measure s z)=test z s.k := by
  have l : s.k≤size s+1 := by unfold size;omega
  apply Bool.eq_iff_iff.mpr
  rw [lowZero,measure,listen.correct a,base,reduced a.valid l,decide_eq_true_eq,
    a.valid.immediate]

theorem measure.high (a : Origin z) (s : Store) :
    highZero s (measure s z)=isYZero (put s z) := by
  rw [highZero,measure,listen.correct a,capacity,reduced a.valid (Nat.le_succ (size s))]
  change _=if pin z then decide (wait z (size s)=0 ∨ capacity s<wait z (size s)+base s)
    else decide (wait z (size s)<base s)
  rw [a.pin]
  rfl

theorem measure.overflow (a : Origin z) (s : Store) :
    Sweep.overflow s (measure s z)=extra z (size s) := by
  have g := a.valid.digit (size s)
  have l := value.lt z (size s)
  have p := radix.min (size s)
  rw [value,a.pin,if_pos rfl,reflect,radix.double] at g
  rw [Sweep.overflow,measure,listen.correct a,capacity]
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  cases e : extra z (size s) <;> rw [e] at g <;> simp at g ⊢ <;> split at g <;> omega

theorem measure.insert (a : Origin z) (s : Store) :
    Sweep.insert s (measure s z)=Pass.stretchX s z := by
  rw [Sweep.insert,measure,listen.correct a,capacity,reduced a.valid (Nat.le_succ (size s)),
    Pass.stretchX,length,radix.double,tail,capacity,Nat.mul_comm 2 (radix (size s))]

theorem measure.extend (a : Origin z) (s : Store) :
    Sweep.extend s (measure s z)=Pass.stretchY s z := by
  rw [Sweep.extend,measure.overflow a]
  rfl

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe.Distance.Wheel.Bank.Counter.Drive.Octet.Mirror.Duo.Sweep
