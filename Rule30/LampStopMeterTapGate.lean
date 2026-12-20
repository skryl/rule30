import Rule30.LampStopMeterTap
import Rule30.LampStopMeterStationaryRun

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
set_option Elab.async false
set_option maxHeartbeats 15000000

/-!
A common one-cell intervention interface for the arithmetic and
comparison switches. An incoming register might be delayed by any
number of pulses. Until then the dormant field stays intact.
-/

namespace Field.Machine.Finite.Beacon.Tap
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter

structure Gate (u : List Bool) (k : Nat) : Prop where
  live : 0<k
  size : 12*k≤width u
  pass (c : Bool) : Works (register c) (register c) u k
  shift {x s : Tape} {n : Nat} {c : Bool} (a : 2≤n) (b : Mark x n (register c))
      (d : drop x n=prefixTape u s) :
    steps x 6 (n+2)=(!c) ∧ Mark (steps (changed x n) (12*k-6)) (n+width u) (register (!c)) ∧
    drop (steps (changed x n) (12*k-6)) (n+width u)=fillTrace (stack k) s

theorem compare (a : Bool) : Gate (Compare.path a) 4 := by
  refine ⟨by decide,by rw [Compare.length]; decide,Compare.relay a,?_⟩
  intro x s n c hn h d
  have g : Window x n 76 (Compare.mix a a).testBit := by
    intro i l
    have v : ∀u,∀j : Fin 76,prefixTape (Compare.path u) empty j.val=
        (Compare.mix u u).testBit j.val := by decide +kernel
    change drop x n i=_
    rw [d,early _ _ empty _ (by rw [Compare.length]; omega)]
    exact v a ⟨i,l⟩
  have e := exchange hn h g
  have j := endStock d
  rw [Compare.length] at j ⊢
  rwa [j] at e

theorem ordinary : Gate Select.finish 3 := by
  refine ⟨by decide,by decide,Finite.idle,?_⟩
  intro x s n c hn h d
  have g : Window x n 56 (Station.key false).testBit := by
    intro i l
    have v : ∀j : Fin 56,prefixTape Select.finish empty j.val=
        (Station.key false).testBit j.val := by decide +kernel
    change drop x n i=_
    rw [d,early _ _ empty _ l]
    exact v ⟨i,l⟩
  have e := plain hn h g
  have j := endStock d
  rw [show width Select.finish=56 by rfl] at j
  rwa [j] at e

variable {x : Tape} {u w : List Bool} {k i m n : Nat} {c b : Bool}

theorem cross (g : Gate u k) (r : Works (register (!c)) (register b) w m)
    (hn : 2≤n) (f : Running x n i c) (d : drop x n=prefixTape (u++w) Ripple.tail) :
    let y := steps x (12*i)
    let z := steps (changed y n) (12*k-6)
    let j := n+width (u++w)
    steps y 6 (n+2)=(!c) ∧ Distance x j (i+k) ∧ drop x j=Ripple.tail ∧
      State z j m b := by
  have v := endStock d
  rw [pack] at d
  have a := prepend w Ripple.stable
  have p := transfer (g.pass c) hn f d a
  have e := f.pulses.stock d (prepend u a)
  obtain ⟨pin,h,l⟩ := g.shift hn f.mark e
  rw [stack,cycle a] at l
  obtain ⟨⟨q,_⟩,t⟩ := r (by omega) h l Ripple.stable
  have y := across p.pulses (p.pulses.stock (endStock d) a)
  dsimp only
  rw [count,←Nat.add_assoc]
  rw [count,←Nat.add_assoc] at v
  exact ⟨pin,y,v,t,truncate q (short _),endStock l⟩

end Field.Machine.Finite.Beacon.Tap
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
