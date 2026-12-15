import Rule30.DoubleTapeProbeDuoMotion

/-! Widen on a live rollover. For a lower rollover, the length of
the last part of the old pass is R·(Y+1). At the enlarged zero,
replay this interval twice less R. This moves the upper field left
by one digit and puts R into the enlarged lower field. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe.Distance.Wheel.Bank.Counter.Drive.Octet.Mirror.Duo
set_option Elab.async false

def tail (s : Store) (z : Memory) := capacity s-wait z (size s)
def shift (s : Store) (z : Memory) :=
  advance (stop z (size s+1)) (2*tail s z-base s)
def raise (s : Store) (z : Memory) := advance (grow z (size s)) (capacity s)

variable {s : Store} {x y : Nat} {z : Memory}

theorem tail.correct (p : pin z=true) (l : y<height s)
    (e : value z (size s)=
      if base s*(y+1)<capacity s then base s*(y+1) else base s*(y+1)-capacity s) :
    tail s z=base s*(y+1) := by
  have a : base s*(y+1)≤capacity s := by
    rw [capacity.eq]
    exact Nat.mul_le_mul_left _ l
  have f : 0<base s*(y+1) := Nat.mul_pos (by have := base.min s;omega) (by omega)
  have d : wait z (size s)<capacity s := wait.lt ..
  rw [value,p,if_pos rfl,reflect,←show capacity s=radix (size s) from rfl] at e
  unfold tail
  split at e <;> split at e <;> omega

theorem shift.correct (h : Valid z) (p : pin z=true) (l : y<height s)
    (e : tail s z=base s*(y+1)) :
    Valid (shift s z) ∧ value (shift s z) (size s+1)=base s+2*base s*y := by
  have a := h.stop (size s+1)
  have d : base s*(y+1)≤capacity s := by
    rw [capacity.eq]
    exact Nat.mul_le_mul_left _ l
  have f : 0<base s := by have := base.min s;omega
  have u : 2*tail s z-base s<radix (size s+1) := by
    rw [radix.double,←show capacity s=radix (size s) from rfl,e]
    have := base.le s
    omega
  refine ⟨a.1.after _,?_⟩
  rw [shift,a.1.back _ _ u a.2.2,a.2.1,p,if_pos rfl,e,Nat.mul_succ,
    Nat.mul_assoc 2 (base s) y]
  omega

theorem raise.correct (h : Valid z) (p : pin z=true) (s : Store) :
    Valid (raise s z) ∧ value (raise s z) (size s+1)=value z (size s)+capacity s := by
  have a := h.grow (size s)
  have q : capacity s≤radix (size s+1) := by rw [capacity,radix.double];omega
  have d := value.lt z (size s)
  refine ⟨a.1.after _,?_⟩
  rw [raise,forward a.1 (a.2.1.trans p) q,a.2.2,capacity,radix.double,if_pos (by omega)]

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe.Distance.Wheel.Bank.Counter.Drive.Octet.Mirror.Duo
