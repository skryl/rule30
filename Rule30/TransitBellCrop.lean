import Rule30.TransitBellClass

/-!
A finite witness for every discrepancy. At the decisive depth,
a rectangle reaches the pilot's five marker sites and the parity
site. Those sites pin the entire right tail at every later tick.
-/
namespace Rule30.Transit.Stride.Chime
open HeadPilot (seed live)
open ForwardSlice (site lag)
open Ruler (frame)
open Drift.Movie (strip)

variable {s u z w k t r : Nat}

def movie (s z t : Nat) := strip z (live s) t (site 0 lag t)

def crop (w : Nat) (f : Fin z → Nat → Bool) := fun j => fun i : Fin w => f j i.val

def pictures (z k w s : Nat) (g : Fin z → Fin w → Bool) :=
  ∃ t, lag t=k ∧ crop w (movie s z t)=g

theorem point (s : Nat) (h : lag t=k) (i : Fin z) (n : Nat) :
    movie s z t i n=frame seed (32*s+1+(t+i.val)) (↑n-k-i.val) := by
  rw [Ruler.add,frame,movie,strip,live,site,h,
    show (0:Int)-↑k+↑t+↑n=↑n-↑k-↑i.val+↑(t+i.val) by omega]

theorem uncrop (a : 0<z) (reach : k+12≤w) (height : k+z≤w)
    (h : lag t=k) (g : lag r=k) (e : crop w (movie s z t)=crop w (movie u z r)) :
    movie s z t=movie u z r := by
  have f (i : Fin z) (n : Nat) (b : n<w) :
      movie s z t i n=movie u z r i n := congrFun (congrFun e i) ⟨n,b⟩
  have eq (j : Int) (l : 0≤j) : frame seed (32*s+1+t) j=frame seed (32*u+1+r) j := by
    have p (i : Int) (lo : 0≤i) (hi : i≤11) :
        frame seed (32*s+1+t) i=frame seed (32*u+1+r) i := by
      have q := f ⟨0,a⟩ (i+↑k).toNat (by omega)
      rw [point s h,point u g] at q
      simpa only [Nat.add_zero,Int.natCast_zero,Int.sub_zero,
        show ↑(i+↑k).toNat-(k:Int)=i by omega] using q
    have high : HeadPilot.five (frame seed (32*s+1+t))=
        HeadPilot.five (frame seed (32*u+1+r)) := by
      unfold HeadPilot.five
      rw [p 7 (by decide) (by decide),p 8 (by decide) (by decide),p 9 (by decide) (by decide),
        p 10 (by decide) (by decide),p 11 (by decide) (by decide)]
    rw [HeadPilot.display,HeadPilot.display] at high
    have bit := p 0 (by decide) (by decide)
    rw [(HeadPilot.drive _).1,(HeadPilot.drive _).1,Bool.eq_iff_iff,
      decide_eq_true_iff,decide_eq_true_iff] at bit
    have same : ∀ a b : Fin 26, HeadPilot.pattern a.val=HeadPilot.pattern b.val →
        (a.val%2=0 ↔ b.val%2=0) → a.val=b.val := by decide +kernel
    have c := same ⟨(32*s+1+t)%26,by omega⟩ ⟨(32*u+1+r)%26,by omega⟩
    simp only [HeadPilot.pattern,Nat.mod_mod] at c
    have left := c high (by omega)
    rw [HeadPilot.mod26 _ _ l,HeadPilot.mod26 (32*u+1+r) _ l,left]
  funext i n
  by_cases l : n<w
  · exact f i n l
  rw [point s h,point u g,←Nat.add_assoc,←Nat.add_assoc (32*u+1),Ruler.add,Ruler.add seed (32*u+1+r)]
  exact Ruler.same eq _ _ (by have := i.isLt;omega)

theorem fromCrop (a : 0<z) (reach : k+12≤w) (height : k+z≤w)
    (e : pictures z k w s=pictures z k w u) :
    views lag 0 1 z (live s) k=views lag 0 1 z (live u) k := by
  have side {i j : Nat} (p : pictures z k w i=pictures z k w j) {c f}
      (h : views lag 0 1 z (live i) k c f) : views lag 0 1 z (live j) k c f := by
    obtain ⟨v,h,rfl,rfl⟩ := h
    have g : pictures z k w j (crop w (movie i z v)) := by rw [←p];exact ⟨v,h,rfl⟩
    obtain ⟨r,u,d⟩ := g
    exact ⟨r,u,by omega,uncrop a reach height u h d⟩
  funext c f
  exact propext ⟨side e,side e.symm⟩

theorem toCrop (e : views lag 0 1 z (live s)=views lag 0 1 z (live u)) (k w : Nat) :
    pictures z k w s=pictures z k w u := by
  have side {i j : Nat} (p : views lag 0 1 z (live i)=views lag 0 1 z (live j)) {g}
      (h : pictures z k w i g) : pictures z k w j g := by
    obtain ⟨v,a,rfl⟩ := h
    have f : views lag 0 1 z (live j) k (v%1) (movie i z v) := by rw [←p];exact ⟨v,a,rfl,rfl⟩
    obtain ⟨r,b,_,d⟩ := f
    exact ⟨r,b,congrArg (crop w) d⟩
  funext g
  exact propext ⟨side e,side e.symm⟩

theorem sixCrop (s u : Nat) : pictures 6 4 16 s=pictures 6 4 16 u ↔ s%26=u%26 :=
  ⟨fun e => sixRead (fromCrop (by decide) (by decide) (by decide) e),
    fun h => toCrop ((six s u (m:=1) (by decide)).mpr h) _ _⟩

theorem sevenCrop (s u : Nat) : pictures 7 10 22 s=pictures 7 10 22 u ↔ s%104=u%104 :=
  ⟨fun e => sevenRead (fromCrop (by decide) (by decide) (by decide) e),
    fun h => toCrop ((seven s u (m:=1) (by decide)).mpr h) _ _⟩

end Rule30.Transit.Stride.Chime
