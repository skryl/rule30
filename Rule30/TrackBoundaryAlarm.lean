import Rule30.TrackBoundaryResult

namespace Rule30.TrackBoundary
open Ruler (frame)
open Rotor.Front.Pair.Compass.Queue
open TrackChime.Cycle (delta search bound returns)
open ForwardLoom.B75
set_option Elab.async false
variable {x y : Row} {R p n t i j k : Nat} {d a : Int}

open TagRelay.Apex (sensor)
open TagRelay.Apex.Beacon.Long (test)
variable {dense : Bool} {m : Nat}

theorem again (g : West x R) (l : 0<p) (e : frame x p=x) (h : 2*p≤t) :
    test m dense x (t+R) ↔ test m dense x t := by
  have z : sensor= -884 := rfl
  have a (j : Nat) : run x (t+R+j) sensor=run x (t+j) sensor := by
    rw [Nat.add_right_comm]
    exact late g l e (by omega)
  unfold test
  simp only [a]

theorem earlier (g : West x R) (l : 0<p) (e : frame x p=x)
    (v : test m dense x t) : ∃s, s<2*p+R ∧ test m dense x s := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases b : t<2*p+R
    · exact ⟨t,b,v⟩
    have a := g.1
    apply ih (t-R) (by omega)
    apply (again g l e (by omega)).mp
    rwa [Nat.sub_add_cancel (by omega)]

theorem firstAlarm (g : West x R) (l : 0<p) (h : ∀i≥d,frame x p i=x i)
    (v : test m dense x t) (f : ∀s<t,¬test m dense x s) (b : 2*p+R≤t) :
    frame x p (tap x d p R)≠x (tap x d p R) := by
  intro q
  obtain ⟨s,u,w⟩ := earlier g l ((exact g h).mp q) v
  exact f s (by omega) w

theorem receiver {policy : Diagonal.Policy} (g : Diagonal.Armed policy x 0) :
    West x Diagonal.round := by
  have e := (Diagonal.visit g 35).base
  rw [show Diagonal.control policy 0 35=Diagonal.control policy 0 0 from
    Diagonal.periodic (p:=policy) 0 0] at e
  exact ⟨by decide,fun i l => (e i l).trans (g.base i l).symm⟩

theorem irregular (h : ∀n,∃i≥n,Diagonal.data x (i+35)≠Diagonal.data x i) :
    Dynamic x Diagonal.round := by
  refine ⟨17,fun m => ?_⟩
  obtain ⟨i,b,g⟩ := h m
  unfold Diagonal.data at g
  refine ⟨1048576*i+13577, by omega, ?_⟩
  unfold Diagonal.round
  rwa [show 1048576*i+13577+1048576*35=1048576*(i+35)+13577 by omega]

end Rule30.TrackBoundary
