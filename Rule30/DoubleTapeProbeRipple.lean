import Rule30.DoubleTapeProbePath

/-! A decoder-free two-bit carry at every depth. At scale k the
raw pair on taps k and k+1 counts modulo four, in a direction
fixed by the initial phase. At twice the interval the upper cell
of this pair is the lower cell of the next pair. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe.Distance.Wheel.Bank.Counter
open Ruler
set_option Elab.async false

def polarity (k a : Nat) :=
  age a (tap k) ^^ age a (tap (k+1)) ^^ age (a+radix k) (tap (k+1))
def pair (x : Row) (k : Nat) := (x (tap k)).toNat+2*(x (tap (k+1))).toNat
def stride (k a : Nat) := if polarity k a then 3 else 1
def next (x : Row) (k : Nat) := frame x (duration (radix k))

structure Gate (x : Row) (k : Nat) (c : Bool) : Prop where
  low : next x k (tap k)= !x (tap k)
  high : next x k (tap (k+1))=(x (tap (k+1)) ^^ x (tap k) ^^ c)

variable {x : Row} {a n i k : Nat} {c : Bool}

theorem polarity.cycle (k a : Nat) : polarity k (a+radix k)=polarity k a := by
  rw [polarity,polarity,splash,show a+radix k+radix k=a+radix (k+1) by
    rw [radix.double];omega,splash]
  cases age a (tap k) <;> cases age a (tap (k+1)) <;>
    cases age (a+radix k) (tap (k+1)) <;> decide

theorem polarity.stable (k a i : Nat) :
    polarity k (a+radix k*i)=polarity k a := by
  induction i with
  | zero => simp
  | succ i ih => rw [Nat.mul_succ,←Nat.add_assoc,polarity.cycle,ih]

theorem polarity.aligned (k : Nat) : polarity k 0=mask (k+1) (radix k) := by
  rw [polarity,Nat.zero_add,
    show age 0=zero by rw [age,show duration 0=0 by rfl,Ruler.origin],
    zero.west _ (tap.bounds _).2,zero.west _ (tap.bounds _).2,
    Bool.false_xor,Bool.false_xor]
  rfl

theorem Gate.count (h : Gate x k c) :
    pair (next x k) k=(pair x k+if c then 3 else 1)%4 := by
  rw [pair,pair,h.low,h.high]
  cases x (tap k) <;> cases x (tap (k+1)) <;> cases c <;> decide

theorem Band.gate (h : Band x (k+1) a n) (le : radix k≤n) :
    Gate x k (polarity k a) := by
  obtain ⟨y,v,g⟩ := h
  have lt := rays.lower k
  have b := (Counter.tap.bounds (k+1)).2
  have eq := Ruler.same g (duration (radix k))
  constructor
  · rw [next,eq _ (by omega),g _ (by omega),v.toggle le]
  rw [next,eq _ (Int.le_refl _),g _ (Int.le_refl _),g _ (by omega),
    (v.advance le).west _ (by omega),v.west _ (by omega),
    v.west _ (by have := (Counter.tap.bounds k).2;omega),polarity]
  cases age a (Counter.tap k) <;> cases age a (Counter.tap (k+1)) <;>
    cases age (a+radix k) (Counter.tap (k+1)) <;> decide

/-- Sample at any fixed initial phase, then every P intervals.
The same raw two-bit gate runs each time with the same polarity. -/
theorem Band.ripple (h : Band x (k+1) a n) (le : radix k*(i+1)≤n) :
    Gate (frame x (duration (radix k*i))) k (polarity k a) := by
  rw [Nat.mul_succ] at le
  have v := (h.advance (i:=radix k*i) (by omega)).gate (by omega)
  rwa [polarity.stable] at v

theorem Band.count (h : Band x (k+1) a n) (le : radix k*i≤n) :
    pair (frame x (duration (radix k*i))) k=(pair x k+stride k a*i)%4 := by
  induction i with
  | zero =>
    rw [Nat.mul_zero,show duration 0=0 by rfl,Ruler.origin,Nat.mul_zero,Nat.add_zero]
    exact (Nat.mod_eq_of_lt (by
      unfold pair
      have := Bool.toNat_le (x (Counter.tap k))
      have := Bool.toNat_le (x (Counter.tap (k+1)))
      omega)).symm
  | succ i ih =>
    have v := (h.ripple le).count
    rw [Nat.mul_succ] at le
    rw [next,ih (by omega)] at v
    rw [Nat.mul_succ,
      show duration (radix k*i+radix k)=duration (radix k*i)+duration (radix k)
        by unfold duration;omega,Ruler.add]
    rw [v,Nat.mod_add_mod,Nat.mul_succ,←Nat.add_assoc]
    rfl

/-- The three physical cells participate in two different gate
transitions. The first gate writes the middle cell on the first
interval. The second uses that *written* cell as its input and
updates the third on the next two intervals. -/
theorem Live.chain (h : Live x a n) (le : 3*radix k≤n) :
    Gate x k (polarity k a) ∧
    Gate (next x k) (k+1) (polarity (k+1) (a+radix k)) ∧
    next (next x k) (k+1) (tap (k+2))=
      (next x k (tap (k+2)) ^^
        (x (tap (k+1)) ^^ x (tap k) ^^ polarity k a) ^^ polarity (k+1) (a+radix k)) := by
  have f := (h.band (k+1)).gate (by omega)
  have v := h.advance (i:=radix k) (by omega)
  have g : Gate (next x k) (k+1) _ :=
    (v.band (k+2)).gate (by rw [radix.double];omega)
  exact ⟨f,g,by rw [g.high,f.high]⟩

theorem Live.allPairs (h : Live x a n) (le : 3*radix k≤n) (b d : Bool) :
    ∃ i<4, let y := frame x (duration (radix k*i));
            y (tap k)=b ∧ y (tap (k+1))=d := by
  let atIndex (u v z l r : Bool) :=
    ((l.toNat+2*r.toNat+4-(u.toNat+2*v.toNat))*(if z then 3 else 1))%4
  have table : ∀ u v z l r : Bool,
      (u.toNat+2*v.toNat+(if z then 3 else 1)*atIndex u v z l r)%4=l.toNat+2*r.toNat :=
    by decide +kernel
  have q := table (x (tap k)) (x (tap (k+1))) (polarity k a) b d
  let i := atIndex (x (tap k)) (x (tap (k+1))) (polarity k a) b d
  have lt : i<4 := Nat.mod_lt _ (by decide)
  refine ⟨i,lt,?_⟩
  have hle : radix k*i≤n :=
    Nat.le_trans (Nat.mul_le_mul_left _ (show i≤3 by omega)) (by rw [Nat.mul_comm];exact le)
  have e := ((h.band (k+1)).count hle).trans q
  exact (show ∀ u v l r : Bool, u.toNat+2*v.toNat=l.toNat+2*r.toNat → u=l ∧ v=r
    by decide) _ _ _ _ e

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe.Distance.Wheel.Bank.Counter
