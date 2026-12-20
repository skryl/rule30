import Rule30.BlankCodeSmall
import Rule30.BlankCodeSize

/-!
On every orbit with a first high site, bounded-width tilings with a
blank and one additional word disappear permanently. Width, word and
grid alignment may all be chosen separately at each visit. For a
finite seed the required width after startup is at least 2t−15.
-/
namespace Rule30.BlankCode

variable {m n t : Nat} {w x y : Row} {b d : Int}

variable {s : Row} {c i : Int} {h u v : Nat}
open Center
open Center.Reverse (word short)

/-- For steady support, even changing the code at each reading does
not permit small tiles. The width must grow at least linearly. -/
theorem linear (a : Edge x b) (stable : Steady x) (age : 14≤t)
    (p : 2≤m) (c : Tiled m w (run x t)) : 2*t<m+16 := by
  have edge := a.after t
  have used : Used m w := by
    obtain ⟨r,y,g⟩ := c
    have e := edge.1
    rw [g,code,Bool.and_eq_true] at e
    exact ⟨_,Int.emod_nonneg _ (by omega),Int.emod_lt_of_pos _ (by omega),e.2⟩
  obtain ⟨_,f⟩ := used.first
  obtain ⟨s,q⟩ := f.normal c edge
  obtain ⟨_,l,v⟩ := spread a stable (narrow a age p q) q
  have r := v.hi
  omega

/-- Every finite nonempty seed has the same bound. -/
theorem finite (a : Edge x b) (z : Ends x) (age : 14≤t)
    (p : 2≤m) (c : Tiled m w (run x t)) : 2*t<m+16 :=
  linear a z.steady age p c

/-- A single baseline suffices for every subsequent choice of code.
This allows a one-time change from unbounded to bounded support. -/
theorem baseline (a : Edge x b) :
    ∃r : Nat, ∀t, r+14≤t → ∀m w, 2≤m → Tiled m w (run x t) → 2*(t-r)<m+16 := by
  obtain ⟨r,p⟩ := eventually x
  refine ⟨r,fun t l m w wide q => ?_⟩
  have g : Tiled m w (run (run x r) (t-r)) := by
    rwa [←run_add,Nat.add_sub_of_le (by omega)]
  exact linear (a.after _) p (by omega) wide g

/-- Only finitely many ticks admit any such tiling of bounded width,
even when the eastern half-line of the seed is completely arbitrary. -/
theorem disappear (a : Edge x b) (M : Nat) :
    ∃T, ∀t, T≤t → ∀m w, 2≤m → m≤M → ¬Tiled m w (run x t) := by
  obtain ⟨r,p⟩ := baseline a
  refine ⟨r+14+M/2,fun t l m w wide bound q => ?_⟩
  have e := p t (by omega) m w wide q
  omega

end Rule30.BlankCode
