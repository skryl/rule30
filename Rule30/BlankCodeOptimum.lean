import Rule30.BlankCodeSpan

/-!
Exact optimal two-word width for each nonempty finite seed,
uniformly from a time depending only on its initial span.
-/
namespace Rule30.BlankCode

variable {m n t : Nat} {w x y : Row} {b d : Int}

variable {s : Row} {c i : Int} {h u v : Nat}
open Center
open Center.Reverse (word short)

theorem Layout.only (q : Layout m x b s) (f : Whole x b c) (l : c<b+↑m) :
    s=Counter.one := by
  have o := f.ordered
  funext k
  have h := q k 0 (by omega) (by omega)
  rw [Int.add_zero,Int.add_zero,f.first.1,Bool.and_true] at h
  by_cases e : k=0
  · subst k
    rw [←h,Int.zero_mul,Int.add_zero,f.first.1]
    rfl
  rw [Counter.one,decide_eq_false e,←h]
  by_cases d : k<0
  · have h := Int.mul_neg_of_neg_of_pos d (show 0<(m:Int) by omega)
    exact f.first.2 _ (by omega)
  have u := Int.mul_le_mul_of_nonneg_right (show 1≤k by omega) (show 0≤(m:Int) by omega)
  rw [Int.one_mul] at u
  exact f.ends _ (by omega)

/-- A second nonempty tile would force total width at least 4t−30.
The two outer edges separate by only two sites per tick. -/
theorem Whole.room (f : Whole x b c) (old : c-b+31<2*(t:Int)) (wide : 2≤m)
    (r : Tiled m w (run x t)) : c+↑t<b-↑t+↑m := by
  have o := f.ordered
  have age : 14≤t := by omega
  have used : Used m w := by
    obtain ⟨r,y,g⟩ := r
    have e := (f.first.after t).1
    rw [g,code,Bool.and_eq_true] at e
    exact ⟨_,Int.emod_nonneg _ (by omega),Int.emod_lt_of_pos _ (by omega),e.2⟩
  obtain ⟨_,h⟩ := used.first
  obtain ⟨s,q⟩ := h.normal r (f.first.after t)
  obtain ⟨d,l,v⟩ := spread f.first f.finite.steady (narrow f.first age wide q) q
  have u := v.hi
  apply Classical.byContradiction
  intro no
  have a := q.repeated (f.after t) (by omega) (by omega) v
  omega

/-- Width m is possible exactly when a single tile covers the whole
occupied interval. There is no restriction on boundary alignment. -/
theorem Whole.optimal (f : Whole x b c) (old : c-b+31<2*(t:Int)) (wide : 2≤m) :
    (∃w, Tiled m w (run x t)) ↔ c-b+1+2*(t:Int)≤↑m := by
  constructor
  · rintro ⟨w,r⟩
    have z := f.room old wide r
    omega
  exact fun l => ⟨_,(f.after t).encode (by omega)⟩

theorem Whole.isolated (f : Whole x b c) (old : c-b+31<2*(t:Int)) (wide : 2≤m)
    (r : Tiled m w (run x t)) (q : Layout m (run x t) (b-↑t) s) :
    s=Counter.one :=
  q.only (f.after _) (f.room old wide r)

theorem singleton (old : 16≤t) (wide : 2≤m) :
    (∃w, Tiled m w (run Counter.one t)) ↔ 2*t+1≤m := by
  have f : Whole Counter.one 0 0 :=
    ⟨Center.single,by decide,fun i l => decide_eq_false (by omega)⟩
  rw [f.optimal (by omega) wide]
  omega


end Rule30.BlankCode
