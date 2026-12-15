import Rule30.DoubleTapeProbeDuoX

/-! An upper increment advances by the entire lower capacity R.
The upper zero test on the resulting row decides whether to
allocate one more bit. The lower field does not change. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe.Distance.Wheel.Bank.Counter.Drive.Octet.Mirror.Duo
set_option Elab.async false

def largeY (s : Store) (z : Memory) := Store.mk (raise s z) s.k (s.l+1)
def incY (s : Store) :=
  let z := motion s true (base s)
  if isYZero (put s z) then largeY s z else finish s z
def decY (s : Store) :=
  if isYZero s then pause s else finish s (motion s false (base s))

variable {s : Store} {x y : Nat} {z : Memory}

theorem put.zero (s : Store) (z : Memory) :
    isYZero (put s z)=true ↔ value z (size s)<base s := race (put s z)

theorem Holds.incHigh (h : Holds s x y) (l : y+1<height s) :
    incY s=finish s (motion s true (base s)) ∧ Holds (incY s) x (y+1) := by
  obtain ⟨g,_,e⟩ := h.increase (base s) (base.le s)
  have b := fits s h.small l
  rw [Nat.mul_succ] at b
  rw [if_pos (by omega)] at e
  have u : isYZero (put s (motion s true (base s)))≠true := by
    rw [Ne,put.zero,e]
    omega
  rw [incY,if_neg u]
  refine ⟨rfl,finish.ready g h.small l ?_⟩
  rw [e,Nat.mul_succ,Nat.add_assoc]

theorem Holds.incTop (h : Holds s x y) (l : y+1=height s) :
    incY s=largeY s (motion s true (base s)) ∧ Holds (incY s) x (y+1) := by
  obtain ⟨g,p,e⟩ := h.increase (base s) (base.le s)
  have eq : x+base s*y+base s=x+capacity s := by
    rw [capacity.eq,←l,Nat.mul_succ,Nat.add_assoc]
  rw [eq,if_neg (by omega),Nat.add_sub_cancel] at e
  have u := (put.zero s (motion s true (base s))).mpr (by rw [e];exact h.small)
  obtain ⟨q,v⟩ := raise.correct g p s
  rw [incY,if_pos u]
  refine ⟨rfl,q,h.small,?_,?_⟩
  · change y+1<2^(s.l+1)
    rw [Nat.pow_succ,←show height s=2^s.l from rfl]
    omega
  change value (raise s (motion s true (base s))) (s.k+(s.l+1))=x+base s*(y+1)
  rw [←Nat.add_assoc,←show size s=s.k+s.l from rfl,v,e,l,capacity.eq]

theorem Holds.plusY (h : Holds s x y) : Holds (incY s) x (y+1) := by
  have v := h.short
  by_cases l : y+1<height s
  · exact (h.incHigh l).2
  exact (h.incTop (by omega)).2

theorem Holds.minusY (h : Holds s x y) : Holds (decY s) x (y-1) := by
  rw [decY]
  split
  next e => rw [show y-1=y by have := h.yzero.mp e;omega];exact h.pause
  next e =>
    have b := h.short
    have v : y≠0 := fun l => e (h.yzero.mpr l)
    have l := Nat.le_mul_of_pos_right (base s) (by omega : 0<y)
    obtain ⟨g,u⟩ := h.decrease (base s) (by omega)
    refine finish.ready g h.small (by omega) ?_
    rw [u,Nat.mul_sub,Nat.mul_one]
    omega

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe.Distance.Wheel.Bank.Counter.Drive.Octet.Mirror.Duo
