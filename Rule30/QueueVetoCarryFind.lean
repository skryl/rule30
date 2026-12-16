import Rule30.QueueVetoCarryActive

/-! Construct all dyadic moving taps with an explicit finite
search radius, even if the underlying period is shorter than
the time the stationary latch takes to turn on. -/
namespace Rule30.QueueVeto.Carry
open Rotor.Front.Pair.Compass.Queue (Panel Fast.Clock)
open Rotor.Front.Pair.Compass.Queue.Flare
open TrackChime
open HiddenTile.Ivy.Fifo (Word line)
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 2300000

def find (y : Row) (d a : Int) (t p R : Nat) :=
  Odometer.first (Cycle.delta y d p) (d-cut a t p R).toNat

theorem witness {x : Row} {t p R : Nat} {d a : Int}
    (g : Cycle.Active (run x (1+t)) R) (v : 0<p)
    (h : ∀i≥d,frame (localRow x a) p i=localRow x a i) :
    let y := localRow x a
    frame y p (d-↑(find y d a t p R))≠y (d-↑(find y d a t p R)) := by
  intro y e
  have z : Cycle.delta y d p (find y d a t p R)=false := by rw [Cycle.delta,e,Bool.xor_self]
  obtain ⟨_,f,u⟩ := Odometer.first_spec (Cycle.delta y d p) (d-cut a t p R).toNat
  have b : find y d a t p R=(d-cut a t p R).toNat := u z
  apply noPeriod g v a
  intro i lo
  by_cases r : d≤i
  · exact h i r
  have w : Cycle.delta y d p (d-i).toNat=false := by
    by_cases l : (d-i).toNat<find y d a t p R
    · exact f _ l
    rw [show (d-i).toNat=find y d a t p R by omega]
    exact z
  rw [Cycle.delta,show d-↑(d-i).toNat=i by omega] at w
  exact (show ∀a b : Bool,(a ^^ b)=false → a=b by decide) _ _ w

def build (x : Row) (a d : Int) (t p R : Nat)
    (g : Cycle.Active (run x (1+t)) R) (v : 0<p)
    (h : ∀i≥d,frame (localRow x a) p i=localRow x a i) : Fast.Clock where
  x := localRow x a
  d := d
  P := p
  E := 0
  H := h
  B j := find (localRow x a) d a t (p*2^j) R
  L j := witness g (Nat.mul_pos v (Nat.two_pow_pos _)) (Cycle.returns p h (2^j))

theorem bounds {x : Row} {a d : Int} {t p R : Nat}
    (g : Cycle.Active (run x (1+t)) R) (v : 0<p)
    (h : ∀i≥d,frame (localRow x a) p i=localRow x a i) (j : Nat) :
    cut a t (p*2^j) R≤(build x a d t p R g v h).tap j := by
  let c := build x a d t p R g v h
  have b : c.distance j≤find c.x d a t (p*2^j) R := (Odometer.first_spec (c.delta j) (c.B j)).1
  have z : find c.x d a t (p*2^j) R≤(d-cut a t (p*2^j) R).toNat := (Odometer.first_spec ..).1
  have e : cut a t (p*2^j) R≤d := by
    apply Int.le_of_not_gt
    intro l
    exact noPeriod g (Nat.mul_pos v (Nat.two_pow_pos j)) a
      (fun i li => Cycle.returns p h (2^j) i (by omega))
  change _≤d-↑(c.distance j)
  omega

end Rule30.QueueVeto.Carry
