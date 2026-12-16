import Rule30.TrackChimeCourierRead
import Rule30.TrackChimeCourierDrift

/-! A launch-time-independent detector at x = -884, including the
whole flight. A guard on four samples is followed at a fixed delay
by the ordinary sparse 379-sample Trio test. -/
namespace Rule30.TrackChime.Courier.TrioStart
open TagRelay TagRelay.Apex
open Beacon.Long (test count)
set_option Elab.async false
set_option maxHeartbeats 1300000

def alarm (x : Row) (t : Nat) := Sink.broken x (t+5) ∧
  test count false x (t+5387607418616635)

variable {x : Row} {k t m : Nat}

theorem mark (g : Launched x k) (m j : Nat) (u : j=5 ∨ j=6) :
    run x (epoch k+1048576*m+j) Apex.sensor=true := by
  have h := loaded g m
  unfold Trio.tape Trio.slot Gate.issue at h
  have a := Beacon.hears h (by decide) (t:=j) (by omega)
  have v (i : HiddenTile.Holly.Home.Sixteen.Nibble) : Fixed.tone i j=true := by
    rcases u with rfl|rfl <;>
      rw [Fixed.tone,if_neg (by omega)] <;> decide +kernel
  rw [run_add,run_add]
  exact a.trans (v _)

theorem guard (g : Launched x k) (m : Nat) :
    Sink.broken x (epoch k+1048576*m+5) := by
  rw [Sink.broken,show epoch k+1048576*m+5+73400320=epoch k+1048576*(m+70)+5 by omega,
    show epoch k+1048576*m+5+146800640=epoch k+1048576*(m+140)+5 by omega,
    show epoch k+1048576*(m+70)+5+1=epoch k+1048576*(m+70)+6 by omega,
    mark g (m+70) 6 (by decide)]
  have h (i : Nat) : run x (epoch k+1048576*i+5) Apex.sensor=true :=
    mark g i 5 (by decide)
  rw [h,h,h]
  decide

theorem sound (g : Launched x k) (a : alarm x t) : fired x k := by
  have b := Sink.boundedPort (y:=west) (b:=payload x k) (k:=k) g a.1
  have e : epoch k≤t+5387607418616635 := by unfold Sink.arrival at b;unfold epoch;omega
  obtain ⟨u,w⟩ := Nat.exists_eq_add_of_le e
  have r := a.2
  rw [w,sensor g] at r
  obtain ⟨n,_,z⟩ := r
  exact (recognized x k).mp ⟨n,z⟩

theorem again (g : Launched x k) (a : state x k m=3) (n : Nat) (l : m≤n) :
    alarm x (epoch k+1048576*n) := by
  refine ⟨guard g n,?_⟩
  rw [show epoch k+1048576*n+5387607418616635=
      epoch k+(1048576*(n+5138022822)+15163) by omega,sensor g]
  exact ⟨_,rfl,holds a (by omega)⟩

theorem exact (g : Launched x k) : (∃t,alarm x t) ↔ fired x k := by
  constructor
  · rintro ⟨_,z⟩;exact sound g z
  intro h
  obtain ⟨n,e⟩ := (recognized x k).mpr h
  exact ⟨_,again g e n (Nat.le_refl _)⟩

theorem forever (g : Launched x k) :
    (∃m,∀n,m≤n → alarm x (epoch k+1048576*n)) ↔ fired x k := by
  constructor
  · rintro ⟨m,z⟩
    exact sound g (z m (Nat.le_refl _))
  intro h
  obtain ⟨n,e⟩ := (recognized x k).mpr h
  exact ⟨n,again g e⟩

end Rule30.TrackChime.Courier.TrioStart
