import Rule30.ForwardLoomProbeChoice

/-! Both outcomes tolerate arbitrary data immediately beyond the
causal cone of the first different observation. -/
namespace Rule30.ForwardLoom.Probe
open Watched.Control
open Seam (LeftOf doubleLow firstGap)

theorem depart {X Y : Row} (h : LeftOf X Y 0) (b : Y 0=true) :
    LeftOf (step X) (step Y) 0 := by
  intro i l
  rw [step,step,h _ (by omega),h _ l]
  by_cases g : i=0
  · rw [g,b];rfl
  rw [h _ (by omega)]

theorem shut {X Y : Row} (h : LeftOf X Y 0)
    (b : ∀t,run Y t 0=true) (s : Nat) : LeftOf (run X s) (run Y s) 0 := by
  induction s with
  | zero => exact h
  | succ s ih => exact depart ih (b _)

theorem quiet_side {X Y : Row} {n : Nat} (h : LeftOf X Y n)
    (g : ¬doubleLow Y) (k : ∀s,n≤s → run Y s 0=true) :
    ¬doubleLow X := by
  have z (u : Nat) : run X u 0=run Y u 0 := by
    by_cases l : u≤n
    · exact h.propagate _ _ (by omega)
    have a : LeftOf (run X n) (run Y n) 0 := by
      intro i e;exact h.propagate _ _ (by omega)
    have p (t : Nat) : run (run Y n) t 0=true := by rw [←run_add];exact k _ (by omega)
    rw [show u=n+(u-n) by omega,run_add,run_add _ n]
    exact shut a p _ _ (by decide)
  rintro ⟨t,f,v⟩
  exact g ⟨t,(z _).symm.trans f,(z _).symm.trans v⟩

theorem loud_side {X Y : Row} {n : Nat} (h : LeftOf X Y (↑n+1))
    (g : firstGap Y n) : firstGap X n := by
  have z (u : Nat) (l : u≤n+1) : run X u 0=run Y u 0 := h.propagate _ _ (by omega)
  refine ⟨⟨(z _ (by omega)).trans g.1.1,(z _ (by omega)).trans g.1.2⟩,?_⟩
  rintro t l ⟨a,b⟩
  exact g.2 t l ⟨(z _ (by omega)).symm.trans a,(z _ (by omega)).symm.trans b⟩

theorem Split.robust {x y r : Nat} (v : Split x y r) {X Y : Row}
    (a : LeftOf X (source x y r) (↑(stop r (extra x y r))+1))
    (b : LeftOf Y (second x y r) (↑(stop r (extra x y r))+1)) :
    ¬doubleLow X ∧ firstGap Y (stop r (extra x y r)) := by
  have h := v.signal
  rw [←Int.natCast_succ] at a
  exact ⟨quiet_side a h.1 (fun _ t => h.2.2.2 _ t),loud_side b h.2.1⟩

end Rule30.ForwardLoom.Probe
