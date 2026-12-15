import Rule30.CompassDuoCapture

/-!
A complete return from a nonempty write keeps two walkers off
the physical origin at every tick, including all cycle boundaries.
The durations are those selected by the Axle origin tests.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Duo

open Axle (charge large small Return)
open Queue (budget body data)
open ForwardBounce (scale stage)
open ForwardRhythm (unit)
open Pulse (Word)

variable {d n Q A U E B z m q t : Nat} {a : Int} {w v : Word}

theorem returning (g : fits d B) (f : A+B*Q=E+U) (l : 4*Q≤E)
    (r : charge A U Q<0) (j : Q=8*(8^m*budget d 1))
    (e : 8^m*(8*E)=8^z*(q*budget d 1)) (h : q%2=1)
    (k : Return (budget d 1) B (512*↑Q) (charge A U Q) t a) :
    Path d ⟨512*↑Q,-3*charge A U Q,0⟩ t (main a) := by
  have p := Axle.positive d
  have u : budget d 1≤8^m*budget d 1 := Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))
  obtain ⟨_,_,_,_,_,_,_,c,b,y,rfl⟩ := k
  obtain ⟨rfl,rfl,rfl⟩ := c.unique (Axle.capture f l j)
  obtain ⟨_,i,_⟩ := Axle.raise p m (show 8^m*budget d 1≤8*E by omega)
  obtain ⟨rfl,rfl,rfl⟩ := b.unique i
  have h₁ := capture g u j f l r
  have h₂ := raise d p m (show 8^m*budget d 1≤8*E by omega) i
  rw [e] at h₂ y
  exact (h₁.thenDo h₂).thenDo (lower d p h z p y)

theorem charged (d n : Nat) (w : Word) :
    charge (budget d (stage n w)) (budget d (unit n)) (budget d (scale n w))<0 := by
  have p := Axle.positive d
  have i := ForwardLocal.within d (Queue.range (3*n) w).2
  have l : budget d 1≤budget d (scale n w) :=
    ForwardLocal.within d (Nat.two_pow_pos _)
  change _≤budget d (scale n w) at i
  rw [stage,ForwardDuet.times,charge,unit]
  omega

theorem cycle (g : fits d (body v)) (l : v≠[]) (h : 0<n)
    (k : Return (budget d 1) (body v) (512*↑(budget d (scale n w)))
      (charge (budget d (stage n w)) (budget d (unit n)) (budget d (scale n w))) t a) :
    Path d ⟨512*↑(budget d (scale n w)),
      -3*charge (budget d (stage n w)) (budget d (unit n)) (budget d (scale n w)),0⟩
        t (main a) := by
  have j : budget d (scale n w)=8*(8^(n-1+w.length)*budget d 1) := by
    rw [Axle.factor,Axle.endPower,show n+w.length=(n-1+w.length)+1 by omega,
      Nat.pow_succ',Nat.mul_assoc]
  exact returning g (Axle.splitCharge d n w v) (Axle.enough d n w v l) (charged d n w)
    j (Axle.scaled d n w v h) (by have := Queue.twice (w++v);omega) k

end Rule30.Rotor.Front.Pair.Compass.Duo
