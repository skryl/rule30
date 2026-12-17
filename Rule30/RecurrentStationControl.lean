import Rule30.RecurrentStation

/-! Changing a generated register bit affects an arbitrary fixed
station repeatedly, even long after the leading difference has passed. -/
namespace Rule30.Recurrent.Station
open Range

variable {x y : Row} {i s : Int} {n : Nat}

/-- A physical difference at or west of a station forces a difference
of the raw gate input there by a known date. -/
theorem difference (h : run x n i ≠ run y n i) (m : i≤s) :
    ∃ d ≤ (s-i).toNat, port (run x (n+d)) s ≠ port (run y (n+d)) s := by
  apply Classical.byContradiction
  intro e
  apply h
  have a : Same (run x n) (run y n) s (s-i).toNat := by
    intro t l
    rw [←run_add,←run_add]
    exact Classical.byContradiction (fun g => e ⟨_,l,g⟩)
  exact a.past (by omega) m

def Differs (x y : Row) (s : Int) :=
  ∀ T : Nat, ∃ t ≥ T, port (run x t) s ≠ port (run y t) s

theorem repeated (i : Int) (g : ∀ k : Nat, n ≤ k →
    frame x (16*k) i ≠ frame y (16*k) i) (s : Int) : Differs x y s := by
  intro T
  let k := n+T+(i-s).toNat
  obtain ⟨d,_,b⟩ := difference (s:=s) (g k (by unfold k;omega)) (by unfold k;omega)
  exact ⟨_,by unfold k;omega,b⟩

variable {a b : Bool}

theorem data (h : Range.Ready x false b) (s : Int) :
    Differs x (invert x latch) s := by
  apply repeated (n:=1) latch
  intro k hk
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.add_comm]
  have f := ((h.forever j).next.shows)
  rw [←frame_add,←Nat.mul_succ] at f
  have e := h.afterData j
  have u := (Prod.mk.inj f).2
  have v := (Prod.mk.inj e).2
  rw [u,v]
  simp

theorem modeChange (h : Range.Ready x a b) (s : Int) :
    Differs x (invert x mode) s := by
  apply repeated (n:=146) mode
  intro k hk
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hk
  have u := (Prod.mk.inj (h.forever (146+j)).shows).1
  have v := (Prod.mk.inj (h.afterMode j)).1
  rw [u,v]
  simp

/-- Two different modes on the original, unedited input family. -/
theorem literalMode (b c : Bool) (s : Int) :
    Differs (Range.start false b) (Range.start true c) s := by
  apply repeated (n:=146) mode
  intro k hk
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.mul_add,show 16*146=2336 by decide,frame_add,frame_add]
  rw [(Prod.mk.inj ((entered false b).forever j).shows).1,
    (Prod.mk.inj ((entered true c).forever j).shows).1]
  decide

/-- Even with the same mode, the data distinguish the full traces. -/
theorem literalData (s : Int) :
    Differs (Range.start false false) (Range.start false true) s := by
  apply repeated (n:=146) latch
  intro k hk
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.mul_add,show 16*146=2336 by decide,frame_add,frame_add]
  rw [(Prod.mk.inj ((entered false false).forever j).shows).2,
    (Prod.mk.inj ((entered false true).forever j).shows).2]
  simp

end Rule30.Recurrent.Station
