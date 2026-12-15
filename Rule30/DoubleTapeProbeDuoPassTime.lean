import Rule30.DoubleTapeProbeDuoPass

/-! In the all-positive protocol the destination is always a
later visit to the same uninterrupted row. The visit count includes
both measurement passes and any growth. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe.Distance.Wheel.Bank.Counter.Drive.Octet.Mirror.Duo
set_option Elab.async false

namespace Pass
variable {Q : Type} {s : Store}

def stretchX (s : Store) (z : Memory) :=
  length z (size s+1)+(2*tail s z-base s)
def stretchY (s : Store) (z : Memory) :=
  (if extra z (size s) then 3*capacity s else 2*capacity s)+capacity s

def delay (s : Store) : Two.Instr Q → Nat
  | .incX _ =>
    let z := motion s true 1
    2*capacity s+1+(if test z s.k then stretchX s z else 2*capacity s)
  | .incY _ =>
    let z := motion s true (base s)
    2*capacity s+base s+(if isYZero (put s z) then stretchY s z else 2*capacity s)
  | .decX .. => if isXZero s then 2*capacity s else 2*capacity s+(capacity s-1)
  | .decY .. => if isYZero s then 2*capacity s else 2*capacity s+(capacity s-base s)
  | .halt => 2*capacity s

theorem stretchX.time (s : Store) (z : Memory) :
    shift s z=advance z (stretchX s z) := (advance.add ..).symm

theorem stretchY.time (s : Store) (z : Memory) :
    raise s z=advance z (stretchY s z) := by
  rw [raise,stretchY,cycles,advance.add]
  rfl

theorem plain (h : Valid s.mem) (a : pin s.mem=true) (b : Nat) :
    advance s.mem (2*capacity s+b)=motion s true b := by
  have e := (observe.ready h (size s)).2.1.trans a
  rw [advance.add,motion,orient,turn,if_pos e.symm]
  rfl

theorem passage (h : Valid s.mem) (a : pin s.mem=true) (i : Two.Instr Q) :
    (command s i).mem=advance s.mem (delay s i) := by
  cases i <;> rw [command,delay]
  · rw [incX,advance.add,plain h a]
    split
    · exact stretchX.time ..
    rfl
  · rw [incY,advance.add,plain h a]
    split
    · exact stretchY.time ..
    rfl
  · rw [lower]
    split
    · rfl
    rw [advance.add]
    rfl
  · rw [upper]
    split
    · rfl
    rw [advance.add]
    rfl
  rfl

theorem stretchX.cost (s : Store) (z : Memory) :
    2*capacity s≤stretchX s z ∧ stretchX s z≤6*capacity s := by
  have w := wait.lt z (size s+1)
  rw [radix.double,←show capacity s=radix (size s) from rfl] at w
  have ub : tail s z≤capacity s := Nat.sub_le ..
  unfold stretchX length
  rw [radix.double,←show capacity s=radix (size s) from rfl]
  omega

theorem stretchY.cost (s : Store) (z : Memory) :
    2*capacity s≤stretchY s z ∧ stretchY s z≤4*capacity s := by
  unfold stretchY
  split <;> omega

theorem delay.cost (s : Store) (i : Two.Instr Q) :
    2*capacity s≤delay s i ∧ delay s i≤9*capacity s := by
  have := base.min s
  have := base.le s
  cases i <;> simp only [delay]
  · have := stretchX.cost s (motion s true 1)
    split <;> omega
  · have := stretchY.cost s (motion s true (base s))
    split <;> omega
  · split <;> omega
  · split <;> omega
  omega

end Pass

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe.Distance.Wheel.Bank.Counter.Drive.Octet.Mirror.Duo
