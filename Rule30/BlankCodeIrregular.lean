import Rule30.BlankCodeShort
import Rule30.BlankCodeSeed

/-!
An irregular code uses arbitrarily spaced, nonoverlapping
copies of a word, with zeros elsewhere. As for a regular grid,
all bounded widths greater than one eventually disappear.
-/
namespace Rule30.BlankCode

variable {m n t : Nat} {w x y : Row} {b d : Int}

variable {s : Row} {c i : Int} {h u v : Nat}
open Center
open Center.Reverse (word short)

variable {S : Int → Prop} {r l : Int}

theorem Copies.linear (e : Edge x b) (z : Steady x) (age : 17≤t)
    (p : 2≤m) (q : Copies m (run x t) (b-↑t) S) : 2*t<m+14 := by
  obtain ⟨d,a,v⟩ := q.spread e z (q.narrow e age p)
  have := v.hi
  omega

theorem Copies.disappear (a : Edge x b) (M : Nat) :
    ∃T, ∀t, T≤t → ∀m S, 2≤m → m≤M → ¬Copies m (run x t) (b-↑t) S := by
  obtain ⟨r,p⟩ := eventually x
  refine ⟨r+17+M/2,fun t l m S wide bound q => ?_⟩
  have g : Copies m (run (run x r) (t-r)) (b-↑r-↑(t-r)) S := by
    rwa [←run_add,Nat.add_sub_of_le (by omega),show b-↑r-↑(t-r:Nat)=b-↑t by omega]
  have e := g.linear (a.after _) p (by omega) wide
  omega

theorem Copies.bound (q : Copies m x b S) (f : Whole x b c)
    (v : Last m (fromEdge x b) d) (l : b+↑m≤c) : b+↑m+d≤c := by
  obtain ⟨i,g,_,e⟩ := q.cover (c-b) (by rw [show b+(c-b)=c by omega];exact f.high)
  have r := q.separate _ _ q.first g (by omega)
  have on := q.matchAt _ g _ v.lo v.hi
  rw [Bool.true_and,show x (b+d)=true from v.on] at on
  by_cases h : c<b+i+d
  · rw [f.ends _ h] at on;contradiction
  omega

theorem Copies.fit (f : Whole x b c) (l : c<b+↑m) : Copies m x b (fun i => i=0) := by
  refine ⟨rfl,fun i j d e h => by omega,?_,?_⟩
  · rintro i rfl
    rw [Int.add_zero]
    exact fun _ _ _ => (Bool.true_and _).symm
  intro r a
  by_cases t : r<0
  · rw [f.first.2 _ (by omega)] at a;contradiction
  by_cases h : c<b+r
  · rw [f.ends _ h] at a;contradiction
  exact ⟨0,rfl,by omega,by omega⟩

theorem Copies.single (q : Copies m x b S) (f : Whole x b c) (l : c<b+↑m) :
    ∀i, S i ↔ i=0 := by
  intro i
  refine ⟨fun a => ?_,fun h => h.symm ▸ q.first⟩
  have o := f.ordered
  have e := q.matchAt _ a 0 (by omega) (by omega)
  rw [Int.add_zero,Int.add_zero,Bool.true_and,f.first.1] at e
  by_cases neg : i<0
  · rw [f.first.2 _ (by omega)] at e;contradiction
  by_cases pos : 0<i
  · have r := q.separate _ _ q.first a pos
    rw [f.ends _ (by omega)] at e;contradiction
  omega

/-- Once 2t > B+26 and t ≥ 17, a seed of span B no longer
admits a representation by two or more disjoint copies. -/
theorem Copies.exact (f : Whole x b c) (age : 17≤t)
    (old : c-b+27<2*(t:Int)) (p : 2≤m) :
    (∃S, Copies m (run x t) (b-↑t) S) ↔ c+↑t<b-↑t+↑m := by
  constructor
  · rintro ⟨S,q⟩
    obtain ⟨d,g,v⟩ := q.spread f.first f.finite.steady (q.narrow f.first age p)
    have u := v.hi
    apply Classical.byContradiction
    intro no
    have r := q.bound (f.after t) v (by omega)
    omega
  exact fun l => ⟨_,Copies.fit (f.after t) l⟩

end Rule30.BlankCode
