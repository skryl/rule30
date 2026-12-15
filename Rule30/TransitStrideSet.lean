import Rule30.TransitStrideStay
import Rule30.TransitDriftMovie

/-!
At each depth, record the set of possible local movies with the
detector's clock reading attached. Each frame may be the entire
right half-line from the detector site. Close preparation ages
in the dyadic topology give exactly the same sets at every depth.
-/
namespace Rule30.Transit.Stride
open Ruler (frame)
open Drift.Movie (strip)
open ForwardSlice (Walk site)

def views (d : Walk) (a : Int) (m z : Nat) (x : Row) (k c : Nat)
    (v : Fin z → Nat → Bool) :=
  ∃ t, d t=k ∧ t%m=c ∧ strip z x t (site a d t)=v

variable {x : Row} {p m z : Nat} {d : Walk} {a b : Int}

theorem transfer (r : Repeat x p (b-(k:Nat)-((z-1:Nat):Int))) {s u t w : Nat}
    (l : d t=k) (j : d w=k) (g : (s+t)%p=(u+w)%p) :
    strip z (frame x s) t (site b d t)=strip z (frame x u) w (site b d w) := by
  funext i n
  have e : (s+(t+i.val))%p=(u+(w+i.val))%p := by
    rw [←Nat.add_assoc,←Nat.add_assoc,←Nat.mod_add_mod (s+t),g,Nat.mod_add_mod]
  have q := r.same e (b-k+n-↑i.val) (by have := i.isLt;omega)
  rw [Ruler.add x s,Ruler.add x u,frame,frame] at q
  unfold strip site
  rw [l,j,show b-↑k+↑t+↑n=b-↑k+↑n-↑i.val+↑(t+i.val) by omega,
    show b-↑k+↑w+↑n=b-↑k+↑n-↑i.val+↑(w+i.val) by omega]
  exact q

theorem alignAll (r : Repeat x p a) (pos : 0<p) (even : p%2=0)
    (v : Stays d) (b : Int) (clock : 0<m) (z : Nat) :
    ∃ N : Nat, ∀ s u : Nat, Common p N s u →
      ∀ t, ∃ w, d w=d t ∧ w%m=t%m ∧
        strip z (frame x s) t (site b d t)=strip z (frame x u) w (site b d w) := by
  let e := (a-b+↑z).toNat
  obtain ⟨K,f⟩ := v.visit p m e
  refine ⟨m+exponent e K,?_⟩
  intro s u h t
  have r₁ := (depth r even b z (d t)).shrink
    (show b-↑(d t)-↑z≤b-↑(d t)-↑(z-1:Nat) by omega)
  by_cases early : d t<K
  · have g := h.congruent (show exponent e (d t)≤m+exponent e K by unfold exponent;omega)
    refine ⟨t,rfl,rfl,transfer r₁ rfl rfl ?_⟩
    rw [←Nat.mod_add_mod s]
    change s%(p*2^exponent e (d t))=u%(p*2^exponent e (d t)) at g
    exact (congrArg (fun i => (i+t)%(p*2^exponent e (d t))) g).trans (Nat.mod_add_mod ..)
  obtain ⟨L,q⟩ := f (d t) (by omega)
  have g := h.aligned (by omega) clock pos (exponent e (d t))
  obtain ⟨i,c,y,h₁⟩ := g.copy clock (Nat.mul_pos pos (Nat.two_pow_pos _)) t L
  exact ⟨L+i,q i c,y,transfer r₁ rfl (q i c) h₁.symm⟩

theorem equal (r : Repeat x p a) (pos : 0<p) (even : p%2=0)
    (v : Stays d) (b : Int) (clock : 0<m) (z : Nat) :
    ∃ N : Nat, ∀ s u : Nat, Common p N s u →
      views d b m z (frame x s)=views d b m z (frame x u) := by
  obtain ⟨N,g⟩ := alignAll r pos even v b clock z
  have one {s u : Nat} (h : Common p N s u) {k c f}
      (a : views d b m z (frame x s) k c f) : views d b m z (frame x u) k c f := by
    obtain ⟨t,rfl,rfl,rfl⟩ := a
    obtain ⟨w,l,j,e⟩ := g s u h t
    exact ⟨w,l,j,e.symm⟩
  refine ⟨N,?_⟩
  intro s u h
  funext k c f
  exact propext ⟨one h,one h.symm⟩

end Rule30.Transit.Stride
