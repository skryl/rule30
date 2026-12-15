import Rule30.ForwardRhythmPoint

/-!
During the setup scan a third walker travels at +4 except for
the long leg of each read. There its speed drops by seven. Both
outcomes of a read therefore contribute the same correction.
-/
namespace Rule30.ForwardRhythm
open Rotor.Front.Pair.Compass
open Queue (budget)
open ForwardBounce (Desk coast)
open ForwardEdge (Port)
open ForwardLocal (Steps steps now rate)

def Ride (d : Nat) (a : Desk) (e : Hit) (x y : Int) :=
  ∃ u v, Steps 4 x (e.port.pose.lag-a.lag) u ∧
    Steps (-3) u (budget d e.long) v ∧ Steps 4 v (budget d e.short) y

inductive Load (d : Nat) : Desk → Int → Int → Port → Int → Int → Prop
  | done {a e i x y} : Read d a i e → e.bit=none → Ride d a e x y →
      Load d a i x (e.save d) e.clock y
  | next {a e i x y b z j r} : Read d a i e → e.bit=some b → Ride d a e x y →
      Load d (e.out d) e.clock y z j r → Load d a i x z j r

variable {d : Nat} {a : Desk} {e : Hit} {z v : Port} {i j k x y r : Int}

theorem Read.travel (f : Read d a i e) :
    now d (e.out d)=now d a+(e.port.pose.lag-a.lag)+budget d e.long+budget d e.short := by
  have := f.1.2.count
  simp only [now,Hit.out,coast,f.1.1,ForwardDuet.times]
  omega

theorem Read.fare (f : Read d a i e) (x y : Int) :
    Ride d a e x y ↔ y=x+4*((now d (e.out d):Int)-now d a)-7*budget d e.long := by
  rw [f.travel]
  constructor
  · rintro ⟨u,v,h,k,l⟩
    rw [l.exact,k.exact,h.exact]
    omega
  intro h
  refine ⟨_,_,steps ..,steps ..,?_⟩
  have g := steps 4 (x+4*↑(e.port.pose.lag-a.lag)+(-3)*↑(budget d e.long)) (budget d e.short)
  rw [show y=x+4*↑(e.port.pose.lag-a.lag)+(-3)*↑(budget d e.long)+4*↑(budget d e.short)
    by omega]
  exact g

theorem Load.unique (g : Load d a i x z j y) (h : Load d a i x v k r) :
    z=v ∧ j=k ∧ y=r := by
  induction g generalizing v k r with
  | done f b m =>
    cases h with
    | done g _ n =>
      obtain rfl := f.unique g
      exact ⟨rfl,rfl,((f.fare ..).mp m).trans ((f.fare ..).mp n).symm⟩
    | next g c _ _ => obtain rfl := f.unique g;rw [b] at c;contradiction
  | next f b m _ ih =>
    cases h with
    | done g c _ => obtain rfl := f.unique g;rw [b] at c;contradiction
    | next g _ n l =>
      obtain rfl := f.unique g
      obtain rfl := ((f.fare ..).mp m).trans ((f.fare ..).mp n).symm
      exact ih l

def size (d q : Nat) : Int := 512*budget d q

theorem size_width (d n : Nat) : width d (n+2)=size d (unit n) := by
  rw [size,width,eight,eight,rate d 8,rate d 8]
  omega

end Rule30.ForwardRhythm
