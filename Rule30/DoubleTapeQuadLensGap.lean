import Rule30.DoubleTapeQuadLensRay

/-!
Compare a hypothetical table crossing with a byte. On the west
of either burst there is a known interval of plain stock. In the
other burst that interval contains a forbidden word.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Quad.Lens
open Ruler Routing.Op Watch
set_option Elab.async false

variable {x y : Row} {q r : State} {f g : Map} {t u i : Nat}

theorem travel (h : Signal x t 675) :
    ∃ (a : Nat) (j : Int), 705≤a ∧ a≤758 ∧ -689≤j ∧ j≤ -664 ∧
      ¬Stripe (run x (t+a)) j 9 := by
  obtain ⟨q,y,b,_,e⟩ := h
  let a := wait q+10*67
  let k := -810+(place q:Int)-9*67
  let j := k-4+a-675
  have z : 705≤a ∧ a≤758 ∧ -689≤j ∧ j≤ -664 := by
    unfold j k a
    rcases cases4 q with rfl|rfl|rfl|rfl <;> decide
  have lane := (b.lane.right 67).1
  rw [←Ruler.add] at lane
  refine ⟨a,j,z.1,z.2.1,z.2.2.1,z.2.2.2,reject (a:=282) ?_ (by decide +kernel)⟩
  intro i hi
  rw [project e (by unfold cells;omega),show j+↑i+↑(675:Nat)=k-4+i+↑a by unfold j;omega]
  exact head lane i hi

theorem incompatible (a : Signal x t 675) (b : Signal x u 195)
    (first : u≤t+660) (last : t≤u+1880) : False := by
  by_cases early : u≤t
  · apply a.fresh (by decide)
    exact b.stripe early (by unfold cells;omega) (by omega) (Or.inl (by omega))
  obtain ⟨w,j,lo,hi,m,n,g⟩ := travel a
  apply g
  exact b.stripe (by omega) (by unfold cells;omega) (by omega) (Or.inl (by omega))

theorem gap (h : Signal x t 675) (s : Site (run x u) f q) (e : u=t+7558)
    (lo : t≤i+2450) (lt : i<u) : ¬sensor.fires (run x i) := by
  intro hit
  have b := Watch.fires.mp hit
  by_cases late : u≤i+1745
  · have c : Site (run (run x i) (u-i)) f q := by
      rw [←run_add,Nat.add_sub_of_le (by omega)]
      exact s
    have := b.gap c (by omega)
    omega
  by_cases after : t+88≤i
  · exact h.clear after (by decide) (by unfold cells;omega) hit
  exact incompatible h (table_signal b).shift (by omega) (by omega)

theorem across (v : Site x f q) (h : Signal (run x 3330) 1612 675)
    (s : Site (run x 12500) g r) (lt : i<12500) :
    sensor.fires (run x i) ↔ i=0 ∧ f=id ∧ q=0 := by
  by_cases start : i=0
  · subst i
    exact (v.detect id).trans (by simp)
  refine iff_of_false ?_ (fun p => start p.1)
  by_cases low : i≤1745
  · exact fun p => start (v.gap (Watch.fires.mp p) low)
  by_cases late : 2492≤i
  · exact gap h.shift s rfl (by omega) lt
  exact (table_signal v).clear (by omega) (by decide) (by unfold cells;omega)

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Quad.Lens
