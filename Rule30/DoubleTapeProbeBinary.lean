import Rule30.DoubleTapeProbeTaps

/-! Read a growing counter from a single snapshot. Each stage uses one
more physical ray and a fixed mask indexed by the already decoded bits.
Neither the elapsed time nor the marker distance is an input. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe.Distance.Wheel.Bank.Counter
open Ruler
set_option Elab.async false

def mask (k r : Nat) := age r (tap k)
def raw (x : Row) (k r : Nat) := x (tap k) ^^ mask k r
def read (x : Row) : Nat → Nat
  | 0 => low x
  | k+1 =>
    let r := read x k
    r+radix k*(raw x k r).toNat
def digit (x : Row) (k : Nat) := raw x k (read x k)

variable {x y : Row} {a n k : Nat}

theorem read.next (x : Row) (k : Nat) :
    read x (k+1)=read x k+radix k*(digit x k).toNat := by rfl

theorem read.local (h : x (-7)=y (-7)) (g : x (-8)=y (-8)) (q : x (-10)=y (-10))
    (t : ∀ i<k, x (tap i)=y (tap i)) : read x k=read y k := by
  induction k with
  | zero => rw [read,read,low,low,Bank.read,Bank.read,value,value,h,g,q]
  | succ k ih =>
    rw [read,read,ih (fun i hi => t i (by omega))]
    simp only [raw,t k (by omega)]

theorem read.same (h : ∀ j≥tap k, x j=y j) : read x (k+1)=read y (k+1) := by
  have b := (tap.bounds k).2
  apply read.local (h _ (by omega)) (h _ (by omega)) (h _ (by omega))
  intro i hi
  apply h
  by_cases e : i=k
  · subst i;exact Int.le_refl _
  exact Int.le_of_lt (rays.earlier (by omega))

theorem Live.raw (h : Live x a n) (k : Nat) :
    raw x k (a%radix k)=decide (a/radix k%2=1) := by
  have u := parity (a%radix k) k (a/radix k)
  rw [Nat.mod_add_div] at u
  have lt := (tap.bounds k).2
  rw [Counter.raw,mask,h.west _ (by omega),u]
  cases age (a%radix k) (tap k) <;> cases decide (a/radix k%2=1) <;> decide

theorem Live.read (h : Live x a n) (k : Nat) : read x k=a%radix k := by
  induction k with
  | zero => exact h.low
  | succ k ih =>
    rw [Counter.read,ih,h.raw,radix.double,Nat.mod_mul]
    rw [show (decide (a/radix k%2=1)).toNat=a/radix k%2 by
      by_cases z : a/radix k%2=1
      · rw [decide_eq_true z,z];rfl
      rw [decide_eq_false z,show a/radix k%2=0 by omega];rfl]

theorem Live.digit (h : Live x a n) (k : Nat) :
    digit x k=decide (a/radix k%2=1) := by rw [Counter.digit,h.read,h.raw]

theorem Live.aligned (h : Live x a n) (z : a%radix k=0) :
    x (tap k)=decide (a/radix k%2=1) := by
  have r := h.raw k
  rw [z,Counter.raw,mask,age,show duration 0=0 by rfl,Ruler.origin,
    zero.west _ (tap.bounds k).2,Bool.xor_false] at r
  exact r

theorem Live.step (h : Live x a (n+1)) :
    Live (frame x 64640) (a+1) n := h.advance (i:=1) (by omega)

theorem Live.increment (h : Live x a (n+1)) (k : Nat) :
    Counter.read (frame x 64640) k=(Counter.read x k+1)%radix k := by
  rw [h.step.read,h.read,Nat.mod_add_mod]

theorem Live.nextBit (h : Live x a (n+1)) (k : Nat) :
    Counter.digit (frame x 64640) k=(Counter.digit x k ^^ decide (Counter.read x k+1=radix k)) := by
  have gt := radix.min k
  have lt := Nat.mod_lt a (show 0<radix k by omega)
  rw [h.step.digit,h.digit,h.read,Nat.add_div (by omega : 0<radix k),
    Nat.div_eq_of_lt (by omega : 1<radix k),Nat.add_zero,
    Nat.mod_eq_of_lt (by omega : 1<radix k)]
  by_cases e : a%radix k+1=radix k
  · rw [if_pos (by omega),decide_eq_true e]
    by_cases odd : a/radix k%2=1
    · rw [decide_eq_true odd,decide_eq_false (by omega)];rfl
    rw [decide_eq_false odd,decide_eq_true (by omega)];rfl
  rw [if_neg (by omega),Nat.add_zero,decide_eq_false e,Bool.xor_false]

theorem Live.exact (h : Live x a n) (lt : a<radix k) : Counter.read x k=a :=
  (h.read k).trans (Nat.mod_eq_of_lt lt)

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe.Distance.Wheel.Bank.Counter
