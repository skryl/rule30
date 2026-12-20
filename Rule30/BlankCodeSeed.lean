import Rule30.BlankCodeOptimum

/-!
Exact minimum width on every row, including all startup ticks,
of Rule 30 from a single high cell.
-/
namespace Rule30.BlankCode

variable {m n t : Nat} {w x y : Row} {b d : Int}

variable {s : Row} {c i : Int} {h u v : Nat}
open Center
open Center.Reverse (word short)

theorem read_one (t i : Nat) :
    Counter.read t i=run Counter.one t (0-↑t+↑i) := by
  rw [Counter.read_eq,Carrier.ray,show (i:Int)-↑t=0-↑t+↑i by omega]

set_option maxHeartbeats 3000000 in
theorem early (h : t<16) (p : 2≤m) (q : Layout m (run Counter.one t) (0-↑t) s) :
    2*t+1≤m := by
  have checked : ∀j : Fin 16, ∀w : Fin 31, 2≤w.val → w.val≤2*j.val →
      ¬∀i : Fin 62, Counter.read j.val i.val =
        (Counter.read j.val (i.val/w.val*w.val) && Counter.read j.val (i.val%w.val)) := by
    decide +kernel
  apply Classical.byContradiction
  intro small
  apply checked ⟨t,h⟩ ⟨m,by omega⟩ p (by change m≤2*t;omega)
  intro i
  dsimp only
  rw [read_one,read_one,read_one]
  exact q.blocks (Center.single.after t) (by omega) _

/-- For the single-high seed, every whole-row code with a blank
and one other word of the same width m ≥ 2 needs m ≥ 2t+1.
Every such width is possible. Alignment and word may depend on t. -/
theorem exact_width (t : Nat) (wide : 2≤m) :
    (∃w, Tiled m w (run Counter.one t)) ↔ 2*t+1≤m := by
  by_cases old : 16≤t
  · exact singleton old wide
  have f : Whole Counter.one 0 0 :=
    ⟨Center.single,by decide,fun i l => decide_eq_false (by omega)⟩
  constructor
  · rintro ⟨w,r⟩
    have edge := Center.single.after t
    have used : Used m w := by
      obtain ⟨u,y,g⟩ := r
      have e := edge.1
      rw [g,code,Bool.and_eq_true] at e
      exact ⟨_,Int.emod_nonneg _ (by omega),Int.emod_lt_of_pos _ (by omega),e.2⟩
    obtain ⟨_,a⟩ := used.first
    obtain ⟨s,b⟩ := a.normal r edge
    exact early (by omega) wide b
  exact fun l => ⟨_,(f.after t).encode (by omega)⟩


end Rule30.BlankCode
