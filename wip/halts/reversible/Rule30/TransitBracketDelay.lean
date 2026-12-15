import Rule30.TransitBracketSensor
import Rule30.TransitBellViews
import Rule30.TransitStrideDepth

/-!
If the source brackets can start arbitrarily far from the first
distinguishing cell, no fixed initial delay helps. The moving path
may also start with any phase in its spatial rounding cycle.
-/
namespace Rule30.Transit.Bracket
open Ruler (frame)

abbrev Visits := Nat → Nat → Prop

def allowed (p q phase start width : Nat) : Visits := fun t k =>
  start≤t ∧ k*p≤t*q+phase ∧ t*q+phase<(k+width)*p

def eventually (D : Visits) (a b : Nat) :=
  ∃ T K : Nat, (∀ t<T, ∀ k, D t k → k≤K) ∧
    ∀ t≥T, ∀ k, D t k → D (t+a) k ∨ (b≤t ∧ D (t-b) k)

def bounded (A : Test) := ∀ K : Nat, ∃ i : Int, ∀ k≤K, ∀ c (x y : Row),
  (∀ j≥i, x j=y j) → A k c x → A k c y

def alarm (D : Visits) (m : Nat) (A : Test) (x : Row) :=
  ∃ t k, D t k ∧ A k (t%m) (frame x t)

abbrev MovieTest (z : Nat) := Nat → Nat → (Fin z → Nat → Bool) → Prop

def observe (D : Visits) (m : Nat) (o : Int) {z : Nat} (A : MovieTest z) (x : Row) :=
  ∃ t k, D t k ∧ A k (t%m) (Drift.Movie.strip z x t (o-↑k+t))

def lift (o : Int) {z : Nat} (A : MovieTest z) : Test := fun k c y =>
  A k c (Drift.Movie.strip z y 0 (o-↑k))

variable {p q a b m z w : Nat} {o : Int} {A : MovieTest z} {D : Visits}

theorem safeStart (h : 0<p) (l : (a+b)*q≤w*p) (r s : Nat) :
    eventually (allowed p q r s w) a b := by
  refine ⟨s+b,(s+b)*q+r,?_,?_⟩
  · rintro t u k ⟨_,v,_⟩
    have := Nat.le_mul_of_pos_right k h
    have := Nat.mul_le_mul_right q (Nat.le_of_lt u)
    omega
  rintro t u k ⟨_,v,e⟩
  rw [Nat.add_mul] at e l
  by_cases f : (t+a)*q+r<k*p+w*p
  · exact .inl ⟨by omega,by rw [Nat.add_mul];omega,by rwa [Nat.add_mul k]⟩
  rw [Nat.add_mul] at f
  have := Nat.mul_le_mul_right q (show b≤t by omega)
  exact .inr ⟨by omega,by omega,by rw [Nat.sub_mul];omega,
    by rw [Nat.sub_mul,Nat.add_mul];omega⟩

theorem range (o : Int) (A : MovieTest z) : bounded (lift o A) := by
  intro K
  refine ⟨o-↑K-z,?_⟩
  intro k l c x y f g
  have u : Drift.Movie.strip z x 0 (o-↑k)=Drift.Movie.strip z y 0 (o-↑k) := by
    funext i j
    unfold Drift.Movie.strip
    exact light_cone (fun u b _ => f u (by have := i.isLt;omega))
  rw [lift,←u]
  exact g

theorem lifted (x : Row) : observe D m o A x ↔ alarm D m (lift o A) x := by
  have u (k t : Nat) : Drift.Movie.strip z (frame x t) 0 (o-↑k)=
      Drift.Movie.strip z x t (o-↑k+t) := by
    funext i j
    rw [Drift.Movie.strip,Drift.Movie.strip,Nat.zero_add]
    exact raw o (fun _ => k) x t i.val j
  simp only [observe,alarm,lift,u]

namespace Plan

variable {α : Type} {f : Plan α}

def late (f : Plan α) (a b : Nat) :=
  ∀ i : Int, ∃ x y v u, ¬f.positive x ∧ f.positive y ∧ ¬f.positive v ∧ ¬f.positive u ∧
    f.age x+a=f.age y ∧ f.age y+b=f.age v ∧ ∀ j≥i, f.row y j=f.row u j

theorem late.excludes (h : f.late a b) (am : a%m=0) (bm : b%m=0)
    (path : eventually D a b) {B : Test} (limit : bounded B) :
    ¬(∀ x, f.positive x ↔ alarm D m B (f.row x)) := by
  intro g
  obtain ⟨T,K,early,later⟩ := path
  obtain ⟨i,r⟩ := limit K
  obtain ⟨x,y,v,u,c,d,e,z,h₁,h₂,s⟩ := h i
  obtain ⟨t,k,l,j⟩ := (g y).mp d
  by_cases a' : t<T
  · exact z ((g u).mpr ⟨t,k,l,r k (early t a' k l) _ _ _ (Ruler.same s t) j⟩)
  rcases later t (by omega) k l with p|⟨q,p⟩
  · apply c
    apply (g x).mpr
    refine ⟨t+a,k,p,?_⟩
    rw [Nat.add_mod,am,Nat.add_zero,Nat.mod_mod,f.prepared,←Ruler.add,
      show f.age x+(t+a)=f.age y+t by omega,Ruler.add,←f.prepared]
    exact j
  apply e
  apply (g v).mpr
  refine ⟨t-b,k,p,?_⟩
  have w : (t-b)%m=t%m := by
    have k := align (show b%m=0%m by rw [bm,Nat.zero_mod]) (t-b)
    rwa [Nat.add_sub_cancel' q,Nat.zero_add,eq_comm] at k
  rw [w,f.prepared,←Ruler.add,show f.age v+(t-b)=f.age y+t by omega,Ruler.add,←f.prepared]
  exact j

theorem late.noMovie (h : f.late a b) (am : a%m=0) (bm : b%m=0)
    (pos : 0<p) (width : (a+b)*q≤w*p) (r s : Nat) (o : Int) (A : MovieTest z) :
    ¬(∀ x, f.positive x ↔ observe (allowed p q r s w) m o A (f.row x)) := by
  intro g
  exact h.excludes am bm (safeStart pos width r s) (range o A)
    (fun x => (g x).trans (lifted _))

end Plan
end Rule30.Transit.Bracket