import Rule30.DoubleTapeProbeBeamTrain

/-! A causal search path. Hold each ray for W visits and test for
a change after W/2. Shift west by one ray on a failed trial.
On the physical lattice the head either stays put or advances
one site east on each tick. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe.Distance.Wheel.Bank.Counter.Drive.Octet.Mirror.Duo.Beam
open Sweep
set_option Elab.async false

open Ruler

def ticks (k : Nat) := 256*radix (k+1)
def ticksHalf (k : Nat) := 256*radix k
def rayAt (k d h i : Nat) := ray (d+min (i/ticks k) h)
def bitAt (t k d h i : Nat) := frame (start t).cells i (rayAt k d h i)
def place (k d h i : Nat) := rayAt k d h i+↑i

theorem ticks.split (k : Nat) : ticks k=2*ticksHalf k := by
  rw [ticks,ticksHalf,radix.double]
  omega

theorem ticks.ok (k : Nat) : 0<ticksHalf k ∧ ticksHalf k<ticks k := by
  have := radix.min k
  rw [ticks.split,ticksHalf]
  omega

theorem place.speed (k d h i : Nat) :
    place k d h i≤place k d h (i+1) ∧ place k d h (i+1)≤place k d h i+1 := by
  unfold place rayAt ray
  rw [Nat.succ_div]
  split <;> omega

theorem bitAt.run (t k d h i : Nat) :
    bitAt t k d h i=run (init true).cells (256*t+i) (place k d h i+↑(256*t)) := by
  have e := signal.run t (d+min (i/ticks k) h) i
  rw [place,rayAt,show ray (d+min (i/ticks k) h)+↑i+↑(256*t:Nat)=
      ray (d+min (i/ticks k) h)+↑(256*t+i) by omega]
  exact e

theorem rayAt.step {k h i j : Nat} (d : Nat) (l : i≤h) (m : j<ticks k) :
    rayAt k d h (ticks k*i+j)=ray (d+i) := by
  rw [rayAt,Nat.mul_add_div (by omega),Nat.div_eq_of_lt m,Nat.add_zero,show min i h=i by omega]

theorem rayAt.stays {k h i : Nat} (d : Nat) (l : ticks k*h≤i) :
    rayAt k d h i=ray (d+h) := by
  have p := (Nat.le_div_iff_mul_le (Nat.lt_trans (ticks.ok k).1 (ticks.ok k).2)).mpr
    (show h*ticks k≤i by rw [Nat.mul_comm];exact l)
  rw [rayAt,show min (i/ticks k) h=h by omega]

def trial (f : Nat → Bool) (k i : Nat) :=
  f (ticks k*i) ^^ f (ticks k*i+ticksHalf k)

theorem trial.result {t k d h i : Nat} (l : i≤h) (u : d+i≤address k) :
    trial (bitAt t k d h) k i=decide (d+i=address k) := by
  have p := ticks.ok k
  have a := rayAt.step d l (Nat.lt_trans p.1 p.2)
  rw [Nat.add_zero] at a
  rw [trial,bitAt,bitAt,a,rayAt.step d l p.2,ticks,ticksHalf,Nat.mul_assoc]
  let v := advance (start t) (radix (k+1)*i)
  have x : Valid v := (start.valid t).after _
  have e : tap v k=ray (address k) := by
    rw [show tap v k=tap (start t) k from (start.valid t).stable _ _,tap,address.stable]
  rw [Ruler.add]
  change (v.cells (ray (d+i)) ^^ (advance v (radix k)).cells (ray (d+i)))=_
  have g := x.change k
  rw [e] at g
  by_cases z : d+i=address k
  · rw [decide_eq_true z,z]
    exact (show ∀ b c : Bool, c≠b → (b ^^ c)=true by decide) _ _ g.1
  rw [g.2 _ (by unfold ray;omega : ray (address k)<ray (d+i)),decide_eq_false z]
  simp

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe.Distance.Wheel.Bank.Counter.Drive.Octet.Mirror.Duo.Beam
