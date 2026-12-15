import Rule30.TransitStrideDepth

/-!
An unordered collection of right-facing movies can retain an
exact phase. If a depth is visited for less than one period,
its first visit fixes a specific point in the cycle. Conversely
a full period erases that ordering.
-/
namespace Rule30.Transit.Stride
open Ruler (frame)
open Drift.Movie (strip)
open ForwardSlice (Walk site lag span)

variable {x y : Row} {d : Walk} {m z t w k p s u : Nat} {a b : Int}

theorem recover (e : strip z x t a=strip z y w b) (h i : Nat) (hi : i+h<z)
    (n : Int) (l : -(h:Int)≤n) : run x (t+i) (a+n)=run y (w+i) (b+n) := by
  induction h generalizing i n with
  | zero =>
    have f := congrFun (congrFun e ⟨i,hi⟩) n.toNat
    simpa only [strip,Int.toNat_of_nonneg (by omega : 0≤n)] using f
  | succ h ih =>
    have f := ih (i+1) (by omega) (n+1) (by omega)
    rw [←Nat.add_assoc,←Nat.add_assoc,run,run,step,step,
      show a+(n+1)-1=a+n by omega,show b+(n+1)-1=b+n by omega,
      show a+(n+1)+1=a+(n+2) by omega,show b+(n+1)+1=b+(n+2) by omega,
      ih i (by omega) (n+1) (by omega),ih i (by omega) (n+2) (by omega)] at f
    exact (show ∀ a b c d : Bool, localRule a c d=localRule b c d → a=b by decide)
      _ _ _ _ f

theorem paired (e : views d a m z (frame x s) k=views d a m z (frame x u) k)
    (v : 0<z) (h : d t=k) :
    ∃ w, d w=k ∧ w%m=t%m ∧ ∀ j≥a-↑k-↑(z-1:Nat),
      frame x (s+t) j=frame x (u+w) j := by
  have f : views d a m z (frame x u) k (t%m)
      (strip z (frame x s) t (site a d t)) := by
    rw [←e]
    exact ⟨t,h,rfl,rfl⟩
  obtain ⟨w,g,c,r⟩ := f
  refine ⟨w,g,c,?_⟩
  intro j l
  have b := recover r.symm (z-1) 0 (by omega) (j-(a-↑k)) (by omega)
  rw [site,site,h,g,show a-↑k+t+(j-(a-↑k))=j+t by omega,
    show a-↑k+w+(j-(a-↑k))=j+w by omega] at b
  rw [Ruler.add,Ruler.add x u]
  exact b

theorem short (e : views d a m z (frame x s) k=views d a m z (frame x u) k)
    (v : 0<z) {L W : Nat} (pos : 0<W) (lt : W<p)
    (visit : ∀ t, d t=k ↔ L≤t ∧ t<L+W)
    (read : ∀ t w, d t=k → d w=k → w%m=t%m →
      (∀ j≥a-↑k-↑(z-1:Nat), frame x (s+t) j=frame x (u+w) j) → (s+t)%p=(u+w)%p) :
    s%p=u%p := by
  have next (t : Nat) (b : L≤t ∧ t<L+W) :
      ∃ w, L≤w ∧ w<L+W ∧ (s+t)%p=(u+w)%p := by
    have h := (visit t).mpr b
    obtain ⟨w,g,c,r⟩ := paired e v h
    exact ⟨w,((visit w).mp g).1,((visit w).mp g).2,read t w h g c r⟩
  obtain ⟨w,l,h,r⟩ := next L (by omega)
  have cancel (i j b : Nat) (f : (i+b)%p=(j+b)%p) : i%p=j%p := by
    have g (k : Nat) : ((k+b)%p+(p-b%p))%p=k%p := by
      have m := Nat.mod_lt b (show 0<p by omega)
      rw [Nat.mod_add_mod,Nat.add_assoc,←Nat.add_mod_mod k,
        ←Nat.mod_add_mod b,Nat.add_sub_cancel' (by omega),Nat.mod_self]
      simp
    rw [←g i,f,g]
  by_cases a : w=L
  · exact cancel _ _ L (by rwa [a] at r)
  obtain ⟨t,l',h',r'⟩ := next (L+(L+W-w)) (by omega)
  rw [←Nat.add_assoc,←Nat.mod_add_mod (s+L),r,Nat.mod_add_mod,
    show u+w+(L+W-w)=W+(u+L) by omega,show u+t=t-L+(u+L) by omega] at r'
  have g := cancel _ _ _ r'
  rw [Nat.mod_eq_of_lt lt,Nat.mod_eq_of_lt (by omega)] at g
  omega

theorem forwardBand (k : Nat) (h : 0<k) (t : Nat) :
    lag t=k ↔ span k≤t ∧ t<span k+span k := by
  rw [←Nat.two_mul,←ForwardSlice.expand]
  refine ⟨?_,fun b => ForwardSlice.band b.1 b.2⟩
  intro e
  have l : lag (span (k+1))=k+1 := ForwardSlice.band (Nat.le_refl _)
    (by have := ForwardSlice.positive (k+1);rw [ForwardSlice.expand (k+1)];omega)
  have u : lag (span k-1)=k-1 := by
    cases k with
    | zero => omega
    | succ k =>
      apply ForwardSlice.band <;> have := ForwardSlice.positive k <;>
        simp only [Nat.add_sub_cancel,ForwardSlice.expand k] <;> omega
  constructor
  · apply Classical.byContradiction; intro h'
    have := ForwardSlice.walk.monotone (show t≤span k-1 by omega)
    omega
  apply Classical.byContradiction; intro h'
  have := ForwardSlice.walk.monotone (show span (k+1)≤t by omega)
  omega

end Rule30.Transit.Stride
