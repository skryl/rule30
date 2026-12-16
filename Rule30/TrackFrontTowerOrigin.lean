import Rule30.TrackFrontTower

namespace Rule30.TrackFront.Tower
open Rotor.Front.Pair.Compass.Queue.Flare
open Coupler.Wicket (Ready Low)
open TrackHeartbeat (Beat Settles)
set_option maxRecDepth 4096
set_option Elab.async false
set_option maxHeartbeats 420000

/-! Remove all transients at once. Choose phase zero at each
site by looking at sufficiently late multiples of a period.
Agreement on every finite cone follows from a common multiple. -/

variable {x : Row} {i j : Int} {p q s t T : Nat}

def Often (x : Row) (i : Int) :=
  ∃q T,0<q ∧ ∀m,T≤m → q∣m → run x m i=true

noncomputable def origin (x : Row) : Row := by
  classical
  exact fun i => decide (Often x i)

theorem common (h : 0<p) (g : 0<q) (T : Nat) : ∃u,T≤u ∧ p∣u ∧ q∣u := by
  refine ⟨p*q*T,Nat.le_mul_of_pos_left T (Nat.mul_pos h g),?_,?_⟩
  · exact ⟨q*T,Nat.mul_assoc p q T⟩
  exact ⟨p*T,by rw [Nat.mul_comm p q,Nat.mul_assoc]⟩

theorem align (h : Beat x i p T) (u : T≤s) (v : T≤t)
    (b : p∣s) (d : p∣t) (k : Nat) :
    run x (s+k) i=run x (t+k) i := by
  obtain ⟨r,e⟩ := b
  obtain ⟨l,f⟩ := d
  have a : Beat x i p s := fun j z => h j (by omega)
  have c : Beat x i p t := fun j z => h j (by omega)
  exact (a.repeat l k).symm.trans (by rw [←f,Nat.add_comm s t,e];exact c.repeat r k)

theorem freeze (h : Beat x i p T) (l : 0<p) (u : T≤s) (d : p∣s) :
    origin x i=run x s i := by
  classical
  rw [origin,Bool.eq_iff_iff,decide_eq_true_eq]
  constructor
  · rintro ⟨q,t,m,f⟩
    obtain ⟨k,g,b,v⟩ := common l m (max T t)
    exact (align h u (by omega : T≤k) d b 0).trans (f k (by omega) v)
  intro e
  exact ⟨p,T,l,fun m g y => (align h g u y d 0).trans e⟩

end Rule30.TrackFront.Tower
