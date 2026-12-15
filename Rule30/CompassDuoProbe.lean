import Rule30.CompassDuoSurvey

/-!
Charging during the entire scan agrees with the sign-reversed
Axle charge in triple units. The durations in this proof come
from actual seek steps and the two origin clock returns.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Duo

open Axle (Scan Probe)
open Queue (budget)
open ForwardRhythm (width Hit Read)
open ForwardBounce (Desk coast)
open ForwardEdge (Port)
open ForwardLocal (now)
open ForwardWitness (timings elapsed)

variable {d n L : Nat} {x z y v b : Int} {a : Desk} {p : Port} {e : Hit}

theorem read_time (h : Read d a x e) :
    a.time+(e.long+e.short)=(e.out d).time := by
  simp only [Hit.out,coast,h.1.1]

theorem scan (m : Scan d a x p y L) (w : x=width d n) (g : 0<z) (r : 0≤v) (u : v≤9) :
    now d a≤now d p.pose ∧ Path d (clock x z) (now d p.pose-now d a)
      (clock y (z+96*↑(budget d (p.pose.time-a.time))+v*↑(budget d L))) := by
  induction m generalizing n z v with
  | @stop a x e h =>
    subst x
    have k := elapsed h
    have l := read_time h
    simp only [Hit.save,←l,Nat.add_sub_cancel_left,←k]
    exact ⟨by omega,read h g r u⟩
  | @next a x e _ p y L h _ j ih =>
    subst x
    have k := elapsed h
    have l := read_time h
    have a' := Int.mul_nonneg r (show 0≤(budget d e.long:Int) by omega)
    have f := read h g r u
    obtain ⟨i,q⟩ := ih (timings h).2.1 (z:=z+96*↑(budget d (e.long+e.short))+
      v*↑(budget d e.long)) (v:=0) (by omega) (by decide) (by decide)
    have p' := j.moves
    have e' : p.pose.time-a.time=e.long+e.short+(p.pose.time-(e.out d).time) := by omega
    rw [e',ForwardDuet.times]
    simp only [Int.zero_mul,Int.add_zero] at q
    rw [show z+96*↑(budget d (e.long+e.short)+budget d (p.pose.time-(e.out d).time))+
        v*↑(budget d e.long)=z+96*↑(budget d (e.long+e.short))+v*↑(budget d e.long)+
        96*↑(budget d (p.pose.time-(e.out d).time)) by omega]
    exact ⟨by omega,f.trans q (by omega)⟩

theorem probe (m : Probe d a (width d n) p y b) :
    now d a≤now d p.pose ∧ Path d (main (width d n)) (now d p.pose-now d a) ⟨y,-3*b,0⟩ := by
  obtain ⟨L,w,h,i,j⟩ := m
  have k := ForwardWitness.positive d n
  obtain ⟨a',f⟩ := scan h rfl (z:=3*width d n) (v:=9) (by omega) (by decide) (by decide)
  have l := h.moves
  have q : width d n=↑(budget d L) := by
    cases h with
    | stop h | next h => exact (lengths h).1
  have u : p.pose.time-a.time=L+(p.pose.time-(a.time+L)) := by omega
  have v := i.exact
  have e := j.exact
  rw [show -3*b=3*width d n+96*↑(budget d (p.pose.time-a.time))+9*↑(budget d L)
      by rw [u,ForwardDuet.times];omega]
  exact ⟨a',f.flip⟩

end Rule30.Rotor.Front.Pair.Compass.Duo
