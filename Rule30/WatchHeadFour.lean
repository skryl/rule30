import Rule30.WatchHeadAlarm
import Rule30.CompassFourRead

/-!
Every four-bit reversible program launches the same kind of pulse.
Its stopping rays are exactly the high memory addresses of the
program. In the counter program the same left-moving two-cell test
distinguishes Y=0 from every positive multiple of four at X=1.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Four
open HeadContact (Train Reaches Alarm First probe write)
open Ruler (frame)

namespace Memory
variable (k : Key) (s : State)

def train : Train where
  seed := seed k s
  site := source s
  period := 8192
  active := by decide
  start := first k s
  ready := by
    intro i hi
    have h := (snapshot.ready k s 1 i.toNat).trans (seed.ready k s i.toNat).symm
    rw [Int.toNat_of_nonneg (by omega)] at h
    exact h

theorem train.phase (n : Nat) :
    (train k s).phase n=snapshot k s (16*n) := by
  change frame (seed k s) (8192*n)=frame (seed k s) (512*(16*n))
  rw [←Nat.mul_assoc]

/-- The two independent tap searches, one starting at the first 1
and one at the edge of the 54-cell controller, agree geometrically. -/
theorem train.sameRay (i : Nat) : (train k s).ray i=ray k s i := by
  let e := train k s
  have a : Rightmost (e.phase (2^i)) e.seed (e.ray i) := by
    have h := e.armed i 1
    have v := e.value i 1
    rw [Nat.mul_one] at h v
    have lo := (e.bounds i).1
    exact ⟨by rw [v,e.start.2 _ (by unfold Train.ray;omega)];decide,h⟩
  have b : Rightmost (e.phase (2^i)) e.seed (ray k s i) := by
    unfold e
    rw [train.phase]
    change Rightmost (snapshot k s (16*2^i)) (seed k s) _
    let c := clock k s
    have state : c.state (2^i)=memory (snapshot k s (16*2^i)) := by
      simpa only [c,Odometer.Clock.state,clock] using returns k s (2^i)
    constructor
    · have live := c.high i
      rw [state] at live
      change snapshot k s (16*2^i) (ray k s i)=true at live
      rw [live,seed.blank _ _ _ (.inl (by unfold ray;omega))]
      decide
    intro j hj
    by_cases pos : 0≤j
    · have h := (snapshot.ready k s (2^i) j.toNat).trans (seed.ready k s j.toNat).symm
      rwa [Int.toNat_of_nonneg pos] at h
    have d : (-1-j).toNat<c.tap i := by
      change -1-(c.tap i:Int)<j at hj
      omega
    have w := c.prior i _ d
    rw [state,memory,show -1-(↑(-1-j).toNat:Int)=j by omega] at w
    rw [w,seed.blank _ _ _ (.inl (by omega))]
    rfl
  exact a.unique b

def distance (i : Nat) := (train k s).distance i

theorem distance.eq (i : Nat) : (source s:Int)-↑(distance k s i)=ray k s i :=
  train.sameRay k s i

theorem scan (n i : Nat) :
    Reaches (snapshot k s (16*n)) (source s) (distance k s i) ↔ 2^i ∣ n := by
  rw [←train.phase]
  exact (train k s).scheduled n i

theorem read_write (i m : Nat) :
    let x := snapshot k s (16*(2^i*m))
    let y := snapshot k s (16*(2^i*(m+1)))
    let d := distance k s i
    probe x (source s) d=x (ray k s i) ∧
    write x (source s) d=(!x (ray k s i)) ∧
    write x (source s) d=probe y (source s) d := by
  dsimp only
  rw [←train.phase,←train.phase,←train.sameRay,Nat.mul_succ]
  let e := train k s
  have a := e.armed i m
  exact ⟨a.read,a.cross,(e.reuse a.reaches).2.1.symm⟩

theorem first_contact (i m : Nat) :
    First (snapshot k s (16*(2^i*(2*m+1)))) (source s) (distance k s i/2) := by
  rw [←train.phase]
  exact (train k s).contact i m

end Memory

namespace Counter

theorem launch (n : Nat) :
    install (input 1 (4*n))=(Memory.train key start).phase n := by
  rw [Memory.train.phase,install]
  have h : rank (input 1 (4*n))=16*n := by
    simp [rank,input,show 4*n%2=0 by omega,show 4*n/2=2*n by omega]
    change 8*(2*n)+0=16*n
    omega
  rw [h]

/-- A uniform moving probe fires exactly for a nonzero high count
at this phase. It is allowed arbitrarily long before the first hit. -/
theorem nonzero (n : Nat) :
    (∃ t, Alarm (install (input 1 (4*n))) 2 t) ↔ 0<n := by
  rw [launch]
  exact (Memory.train key start).nonzero n

theorem unbounded (t : Nat) :
    ∃ n u, 0<n ∧ t<u ∧ First (install (input 1 (4*n))) 2 u := by
  obtain ⟨n,u,a,b,c⟩ := (Memory.train key start).unbounded t
  exact ⟨n,u,a,b,by rw [launch];exact c⟩

theorem tap_visit (i m : Nat) :
    let x := install (input 1 (4*(2^i*m)))
    let y := install (input 1 (4*(2^i*(m+1))))
    let d := Memory.distance key start i
    probe x 2 d=x (tap i) ∧ write x 2 d=(!x (tap i)) ∧ write x 2 d=probe y 2 d := by
  dsimp only
  rw [launch,launch,Memory.train.phase,Memory.train.phase]
  exact Memory.read_write key start i m

end Counter
end Rule30.Rotor.Front.Pair.Compass.Four
