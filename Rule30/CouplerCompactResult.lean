import Rule30.CouplerCompactTable

/-! Exact finite-strip criterion and a uniform firing bound
when a single width has no cycle. -/
namespace Rule30.Coupler.Wicket.Compact
open Rotor.Front.Pair.Compass.Queue.Flare
open QueueVeto.FuseTrack.History (Spot Edge)
open QueueVeto.FuseLine (First live pulse)
open Center.Reverse (word short crop)
open Center (word_bit)
set_option maxRecDepth 8192
set_option maxHeartbeats 420000
set_option Elab.async false
open TrackFront (Reports mark absent)


variable {a : Int} {k m n : Nat} {x y z : Row}

theorem record (h : Survives x a (2^n)) (p : 6≤n) : Finite a n := by
  obtain ⟨u,v,l,b,e⟩ := Cascade.duplicate (2^n)
    (fun j => word (run x (11*j)) a n) (fun _ => short ..)
  have state (j : Nat) (g : j≤2^n) : Ready (run x (11*j)) a :=
    before h.1 (fun i w => h.2 i (by omega))
  have r (t : Nat) (g : t≤11*(v-u)) := saved h n u t (by omega)
  refine ⟨v-u,by omega,save x a n u,by omega,fun _ _ => short ..,?_,?_,?_,?_⟩
  · exact transfer (n:=n+1) (fun i y => (r 0 (by omega) i y).symm)
      (by omega) (state u (by omega))
  · intro j g
    rw [r _ (by omega) _ (by omega),←Nat.mul_add]
    have f := h.2 (u+j) (by omega)
    rw [Low] at f
    cases d : run x (11*(u+j)) (a+3) with
    | true => rfl
    | false => exact False.elim (f d)
  · intro t g j y
    rw [step,r t (by omega) _ (by omega),r t (by omega) _ (by omega),
      r t (by omega) _ (by omega),r (t+1) (by omega) _ (by omega),←Nat.add_assoc,run]
    rfl
  intro j y
  rw [r _ (by omega) _ (by omega),r 0 (by omega) _ (by omega),
    show 11*u+11*(v-u)=11*v by omega]
  exact matchWord (state v b) (state u (by omega)) e.symm _ (by omega)

theorem finiteCriterion (a : Int) : Forever a ↔ ∀n,6≤n → Finite a n := by
  constructor
  · rintro ⟨x,h,g⟩ n p
    exact record ⟨h,fun j _ => g j⟩ p
  intro h
  apply (cofinal a).mpr
  intro w
  obtain ⟨m,b,r,l⟩ := h (max w 6) (by omega)
  exact ⟨_,by omega,m,b,read a r,fromChart l⟩

theorem fires (p : 6≤n) (z : ¬Finite a n) (h : Ready x a) :
    ∃j,j<2^n ∧ FirstLow x a j := by
  have t : ∃j,j<2^n ∧ Low x a j := by
    apply Classical.byContradiction
    intro e
    exact z (record ⟨h,fun j u w => e ⟨j,u,w⟩⟩ p)
  obtain ⟨k,l,v⟩ := t
  obtain ⟨j,m⟩ := firstLow (x:=x) (a:=a) ⟨k,v⟩
  have r : j≤k := Nat.le_of_not_gt (fun y => m.2 k y v)
  exact ⟨j,by omega,m⟩

theorem uniform (a : Int) :
    (∀x,Ready x a → ∃j,Low x a j) ↔
    ∃n,6≤n ∧ ∀x,Ready x a → ∃j,j<2^n ∧ FirstLow x a j := by
  constructor
  · intro h
    have r : ¬Forever a := by
      rintro ⟨x,g,u⟩
      obtain ⟨j,l⟩ := h x g
      exact u j l
    rw [finiteCriterion] at r
    obtain ⟨n,y⟩ := Classical.not_forall.mp r
    have e : 6≤n := Nat.le_of_not_gt (fun v => y (fun p => False.elim (by omega)))
    exact ⟨n,e,fun _ g => fires e (fun f => y (fun _ => f)) g⟩
  rintro ⟨n,_,h⟩ x g
  obtain ⟨j,_,l⟩ := h x g
  exact ⟨j,l.1⟩

end Rule30.Coupler.Wicket.Compact
