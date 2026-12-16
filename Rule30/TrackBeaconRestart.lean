import Rule30.TrackBeaconSpoof

/-! Even a complete train, with unique timing and no continuation
from the empty visit, is reproducible after an unauthenticated reset. -/
namespace Rule30.TrackBeacon
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
open Ruler (frame)
set_option Elab.async false

variable {q : Clock} {x : Row} {k t n K i t' n' : Nat} {P Q u v w : Word}

theorem compatible (a : reads q x 0 P u=true) (b : reads q x 0 Q v=true)
    (l : width P u≤width Q v) : P=Q ∧ u=v := by
  suffices reads q (q.row (age q 0 Q v)) 0 P u=true from
    ((decoded ..).mp this).2
  rw [reads,q.band,Nat.mul_zero,Nat.zero_add] at a b ⊢
  intro j h e
  have f : q.tap (width Q v)<j := by
    rcases Nat.eq_or_lt_of_le l with z|z
    · rwa [←z]
    exact Int.lt_trans (q.decreasing z) h
  exact (b _ f e).symm.trans (a _ h e)

theorem deterministic (a : Visit q x k t P n) (b : Visit q x k t' Q n') :
    t=t' ∧ P=Q ∧ n=n' := by
  induction a generalizing t' Q n' with
  | @start P u ha =>
    cases b with
    | @start Q v hb =>
      rcases Nat.le_total (width P u) (width Q v) with l|l
      · obtain ⟨rfl,rfl⟩ := compatible ha hb l
        exact ⟨rfl,rfl,rfl⟩
      obtain ⟨rfl,rfl⟩ := compatible hb ha l
      exact ⟨rfl,rfl,rfl⟩
  | next _ _ ih =>
    cases b with
    | next prev _ =>
      obtain ⟨rfl,rfl,rfl⟩ := ih prev
      exact ⟨rfl,rfl,rfl⟩

theorem blocked (a : Visit q x K t P n) (z : frame x t (pin q K 0)=false)
    (b : Visit q x k t' Q n') : k≤K := by
  induction b with
  | start => omega
  | @next j r Q m prev live ih =>
    by_cases h : j=K
    · subst j
      obtain ⟨rfl,_,_⟩ := deterministic a prev
      rw [z] at live
      contradiction
    omega

theorem retold (s : Train q (board q P w) K)
    (f : ∀k t Q n,Visit q (board q P w) k t Q n → k≤K → Visit q x k t Q n)
    (g : ∀t,∀j≥floor q K,frame x t j=frame (board q P w) t j) :
    Train q x K := by
  have last : ∀i,i≤4 → ∃t Q n,Visit q x (K-i) t Q n ∧
      mark q (frame x t) (K-i) i=true ∧
      frame x t (q.tap (3*K+1))=false := by
    intro i hi
    obtain ⟨t,Q,n,v,z,y⟩ := s.2.2.2 i hi
    refine ⟨t,Q,n,f _ _ _ _ v (by omega),?_,?_⟩
    · rw [repeated (g t) (by omega) hi,z]
    rw [g t _ (Int.le_of_lt (q.decreasing (by omega : 3*K+1<3*K+15))),y]
  obtain ⟨t,Q,n,v,_,z⟩ := last 0 (by decide)
  rw [Nat.sub_zero] at v
  have end0 : frame x t (pin q K 0)=false := z
  refine ⟨s.1,?_,?_,last⟩
  · intro j
    constructor
    · rintro ⟨_,_,_,u⟩
      exact blocked v end0 u
    intro h
    obtain ⟨r,R,m,u⟩ := (s.2.1 j).mpr h
    exact ⟨r,R,m,f _ _ _ _ u h⟩
  intro j r R m u h i hi
  obtain ⟨r',R',m',u'⟩ := (s.2.1 j).mpr (by omega)
  obtain ⟨rfl,rfl,rfl⟩ := deterministic u (f _ _ _ _ u' (by omega))
  rw [g r _ (pin_ge (by omega) hi)]
  exact s.2.2.1 _ _ _ _ u' h i hi

theorem restart (e : Echo x (board q P w)) (s : Train q (board q P w) K) (T : Nat) :
    ∃D,T<D ∧ Train q (frame x D) K := by
  obtain ⟨D,d,f,g⟩ := transcript e K T
  exact ⟨D,d,retold s f g⟩

end Rule30.TrackBeacon
