import Rule30.TwoReachRacePass

/-!
An arrival of actual length n supplies one unit to an arbitrary
base-four bank at its n-th opening. All earlier openings hold.
The same loaded lower tape works independently of that length.
-/
namespace Rule30.Two.Reach.Race.Timed
open Feedback.Five.Arrival
open Rotor.Front.Pair.Compass
open DoubleTape
open Receiver.Socket
open Ruler (frame)

def Bank (x : Row) (d : Fin 4) (ds : List (Fin 4)) :=
  Equipped x false true false (Transfer.width ds.length) (Transfer.template d ds)

variable {x : Row} {n m : Nat} {d : Fin 4} {ds : List (Fin 4)}

theorem Bank.installed (a : Bank x d ds) : Transfer.Installed (inlet x) d ds := by
  intro i lo hi
  by_cases low : i<184
  · exact Equipped.load a (by unfold Transfer.floorRay at lo;unfold Transfer.width;omega) low
  rw [(Equipped.tap a).input _ (by omega) hi,Transfer.template.top _ _ _ (by omega)]

theorem Bank.forced (a : Bank x d ds) : Transfer.Active (Timed.shadow x) d ds 0 := by
  rw [Transfer.Active,Nat.mul_zero]
  refine ⟨timer x,?_⟩
  intro i lo hi
  by_cases low : i<184
  · exact (if_pos low).trans (a.installed _ lo hi)
  rw [(timer x).2 _ (by omega) hi,Transfer.template.top _ _ _ (by omega)]

theorem Bank.direct (a : Bank x d ds) (r : Record 0 x) :
    Transfer.Add (inlet x) ds.length (Transfer.amount d ds) true := by
  obtain ⟨_,_,_,o,c,e⟩ := a.forced.add (Nat.le_refl _)
  rw [Nat.mul_zero,Ruler.origin] at o c e
  have tap := Equipped.tap a
  have u := downstream tap r
  have t := a.forced.2.train (timer x)
  have v : Direction.Cascade.Train (frame (inlet x) 5930) 166 ds := by
    have g := (Transfer.carry (timer x) (a.forced.2.ready (timer x))).2
    exact t.copy (fun _ _ hi => u _ (by omega)) ((u _ (by decide)).trans g)
  have high : Direction.Cascade.last (frame (inlet x) 5930) 166 ds.length=
      Direction.Cascade.last (frame (shadow x) 5930) 166 ds.length := by
    rw [t.correct.2.1,v.correct.2.1,u _ (by decide)]
  have low : Direction.Cascade.closing (frame (inlet x) 5930) 166 ds.length=
      Direction.Cascade.closing (frame (shadow x) 5930) 166 ds.length := by
    have f := v.correct.2.2
    rw [high,u _ (by decide)] at f
    exact Nat.add_right_cancel (f.trans t.correct.2.2.symm)
  obtain ⟨old,pulse,new⟩ := tap.immediate r
  have z : Transfer.value (frame (inlet x) 5922)=Transfer.value (frame (shadow x) 5922) := by
    rw [Transfer.value,Transfer.value,common tap r 183 (by decide),common tap r 182 (by decide)]
  refine ⟨old,pulse,new,?_,?_,?_⟩
  · rw [Transfer.opening,a.installed.digit,v.correct.1]
    rfl
  · rw [Transfer.closing,z,low,Transfer.overflow,high]
    exact c
  rw [Transfer.overflow,high]
  exact e

theorem Bank.run (a : Bank x d ds) (r : Record (Feedback.Five.Arrival.size (Transfer.scale ds.length*n)) x)
    (l : m≤n) :
    Transfer.Add (frame (inlet x) (Transfer.period ds.length*m)) ds.length
      (Transfer.amount d ds) (decide (m=n)) := by
  by_cases g : n=0
  · subst n
    rw [Nat.mul_zero] at r
    rw [show m=0 by omega,Nat.mul_zero,Ruler.origin,decide_eq_true rfl]
    exact a.direct r
  have p : 0<Transfer.scale ds.length*n :=
    Nat.mul_pos (Transfer.scale.pos _) (by omega)
  have t : Direction.Timer (inlet x) (Transfer.scale ds.length*n) false true false := by
    generalize Transfer.scale ds.length*n=k at *
    cases k with
    | zero => omega
    | succ k => exact (Equipped.tap a).timer r
  exact Transfer.Active.add ⟨t,a.installed⟩ l

end Rule30.Two.Reach.Race.Timed
