import Rule30.DoubleTapeProbeCounter

/-! Compute a strictly descending sequence of rays on the same
orbit as the three retained bits. Each ray toggles after its
half-period at every phase. The edge bounds the search. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe.Distance.Wheel.Bank.Counter
open Ruler
set_option Elab.async false

def radix (k : Nat) := 8*2^k
def bound (k : Nat) := 5+2*duration (radix k)
def changed (k d : Nat) := age (radix k) (Ruler.site d) ^^ zero (Ruler.site d)
def depth (k : Nat) := Odometer.first (changed k) (bound k)
def tap (k : Nat) := Ruler.site (depth k)

variable {x : Row} {a n k : Nat}

theorem radix.min (k : Nat) : 8≤radix k := by
  have := Nat.two_pow_pos k
  unfold radix
  omega

theorem radix.double (k : Nat) : radix (k+1)=radix k*2 := by
  rw [radix,radix,Nat.pow_succ,Nat.mul_assoc]

theorem radix.ticks (k : Nat) : duration (radix k)=duration 8*2^k := by
  unfold duration radix
  rw [Nat.mul_assoc]

theorem age.reset (k : Nat) (j : Int) (lo : -10≤j) : age (radix k) j=zero j := by
  by_cases e : -2≤j
  · rw [age.east _ _ e,zero.east _ e]
  have q := load.live (radix k) 0
  obtain ⟨d,b,v,w⟩ := q.bank
  have eq : d=0 ∧ b=false := by
    have z := (show 7*radix k%8=0 by unfold radix;omega)
    rw [z] at w
    exact (show ∀ u : Digit, ∀ s, amount u s=0 → u=0 ∧ s=false by decide +kernel) d b w
  rw [eq.1,eq.2] at v
  have h := v.2 (j+10).toNat (by omega)
  have z := (init.ready false 0 false 0).2 (j+10).toNat (by omega)
  rw [show (-10:Int)+↑(j+10).toNat=j by omega] at h z
  rw [←q.west _ (by omega),h,←z,zero,clearEast,if_pos (by omega)]

theorem bound.left (k : Nat) : Ruler.site (bound k)=edge (radix k) := by
  unfold Ruler.site bound edge
  omega

theorem bound.diff (k : Nat) : age (radix k) (Ruler.site (bound k))≠zero (Ruler.site (bound k)) := by
  rw [bound.left,(age.edge _).1,zero.edge.2 _ (by have := radix.min k;unfold edge duration;omega)]
  decide

theorem tap.first (k : Nat) : Rightmost (age (radix k)) zero (tap k) := by
  obtain ⟨_,prior,last⟩ := Odometer.first_spec (changed k) (bound k)
  constructor
  · intro eq
    have h : changed k (depth k)=false := by unfold tap at eq;simp [changed,eq]
    rw [tap,show depth k=bound k from last h] at eq
    exact bound.diff k eq
  intro j hi
  by_cases pos : 0≤j
  · exact age.reset _ _ (by omega)
  have p := prior (-1-j).toNat (by unfold tap depth Ruler.site at hi;omega)
  simpa [changed,Odometer.blank,show Ruler.site (-1-j).toNat=j by unfold Ruler.site;omega] using p

theorem tap.bounds (k : Nat) : edge (radix k)≤tap k ∧ tap k< -10 := by
  have b : depth k≤bound k := (Odometer.first_spec ..).1
  constructor
  · rw [←bound.left]
    unfold tap Ruler.site
    omega
  exact Int.lt_of_not_ge (fun lo => (tap.first k).1 (age.reset _ _ lo))

theorem rays : Transit.Front.Rays zero (duration 8) tap := by
  intro i
  rw [←radix.ticks]
  exact tap.first i

theorem toggle (a k : Nat) : Rightmost (age (a+radix k)) (age a) (tap k) := by
  rw [Nat.add_comm,←age.add]
  exact Ruler.front (tap.first k) _

theorem splash (a k : Nat) : age (a+radix k) (tap k)= !age a (tap k) :=
  (show ∀ u v : Bool, u≠v → u= !v by decide) _ _ (toggle a k).1

theorem parity (a k m : Nat) :
    age (a+radix k*m) (tap k)=(age a (tap k) ^^ decide (m%2=1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ,←Nat.add_assoc,splash,ih]
    by_cases h : m%2=1
    · rw [decide_eq_true h,decide_eq_false (by omega)]
      cases age a (tap k) <;> decide
    rw [decide_eq_false h,decide_eq_true (by omega)]
    cases age a (tap k) <;> decide

theorem Live.toggle (h : Live x a n) (le : radix k≤n) :
    frame x (duration (radix k)) (tap k)= !x (tap k) := by
  have lt := (tap.bounds k).2
  rw [(h.advance le).west _ (by omega),h.west _ (by omega),splash]

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe.Distance.Wheel.Bank.Counter
