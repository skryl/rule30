import Rule30.CompassGrowthCounterGuardProfile

/-!
A program-independent certificate for shorter stationary guards.
The check concerns every physical tick before the chosen arrival,
including times between observations of the external walker.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Table.Stored.Guard

theorem small : passed 2 43=true := by decide +kernel
theorem warning : passed 2 39=false := by decide +kernel
theorem longer : passed 4 39=true := by decide +kernel

variable {k : Nat} (p : Program k) (c : State k) (n : Nat)

theorem no_earlier {w : Nat} (h : 0<w) (y : passed w (extent p c n)=true)
    {r : Nat} (l : r<deadline p c n) :
    ¬(detector w).fires (run (plain p c n) r) := by
  have z := far p c n
  by_cases e : r<shift p c n
  · intro q
    have f := ((fires _ _).mp q).2 1 (by omega) h
    rw [plain,moving,Fast.origin,(Clock.one.after _).2 _ (by omega)] at f
    contradiction
  let u := deadline p c n-r-1
  have a : u+1≤extent p c n := by unfold u;omega
  rw [passed,List.all_eq_true] at y
  have f := y u (List.mem_range.mpr (by omega))
  intro q
  rw [show r=deadline p c n-(u+1) by unfold u;omega,captured p c n _ a] at q
  simp [q] at f

theorem early_hit {w : Nat} (y : passed w (extent p c n)=false) :
    ∃ r<deadline p c n, (detector w).fires (run (plain p c n) r) := by
  have z := far p c n
  apply Classical.byContradiction
  intro h
  have m : passed w (extent p c n)=true := by
    rw [passed,List.all_eq_true]
    intro u e
    have a : u+1≤extent p c n := List.mem_range.mp e
    have l : deadline p c n-(u+1)<deadline p c n := by omega
    have f : ¬(detector w).fires (run (plain p c n) (deadline p c n-(u+1))) :=
      fun b => h ⟨_,l,b⟩
    rw [captured p c n _ a] at f
    simp [f]
  rw [m] at y
  contradiction

variable (a : address p c n=slot p c n) (d : branch (p (source p c n).pc)=true)
include a d

theorem certified {w : Nat} (h : 0<w) (u : w≤extent p c n)
    (y : passed w (extent p c n)=true) :
    let t := deadline p c n
    let z := detector w
    (∀ i<t, ¬z.fires (run (plain p c n) i) ∧ ¬z.fires (flipped p c n i)) ∧
      ¬z.fires (run (plain p c n) t) ∧ z.fires (flipped p c n t) := by
  refine ⟨?_,window p c n a d u⟩
  intro i l
  have f := no_earlier p c n h y l
  refine ⟨f,?_⟩
  intro q
  apply f
  intro j
  rw [←(impact p c n a d).1 i l _ (by change 0≤(0:Int)+_;omega)]
  exact q j

theorem early_free (e : extent p c n=43) :
    let t := deadline p c n
    (∀ i<t, ¬(detector 2).fires (run (plain p c n) i) ∧
      ¬(detector 2).fires (flipped p c n i)) ∧
      ¬(detector 2).fires (run (plain p c n) t) ∧ (detector 2).fires (flipped p c n t) :=
  certified p c n a d (by decide) (by omega) (by rw [e];exact small)

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Table.Stored.Guard
