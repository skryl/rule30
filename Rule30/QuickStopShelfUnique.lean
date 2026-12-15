import Rule30.QuickStopShelfOutcome

/-! The variable-length eastern record changes the initial
right edge. A near marker prevents any short time shift.
For a long shift the waiting word and the neutral operand
distinguish the initial state from all future rows. -/
namespace Rule30.Quick.Stop.Free.Port.Shelf
open Rotor.Front.Pair.Compass.Queue

private theorem waiting (s : Tape) (t : Nat) (u : t<45) : run (start s) t 3=idle t := by
  cases g : hot s
  · exact negative s g t
  have v := bounds s
  exact (loss s g).1 t (by unfold date;omega)

private theorem shifted {s r : Tape} {u : Nat} (h : start s=run (start r) u) : u=0 := by
  by_cases l : u<1000
  · by_cases e : u=0
    · exact e
    have m : start s (90+↑u)=false := by
      rw [same _ (by omega),(right _).2 _ (by omega)]
    rw [h] at m
    have a : run (start r) u (90+↑u)=run (template r.h) u (90+↑u) := by
      apply light_cone
      intro i _ v
      exact same _ (by omega)
    rw [a,(Flare.Retry.Edge.later (right r.h) u).1] at m
    contradiction
  have b := bounds r
  cases g : hot r
  · have j : u%11=0 := by
      by_cases p : u%11=0
      · exact p
      obtain ⟨i,k,v⟩ := minimal (u%11) (by omega) (by omega)
      have e := waiting s i (by omega)
      rw [h,←run_add,negative r g] at e
      apply False.elim
      apply v
      rw [←e,idle,idle,show (u+i)%11=(i+u%11)%11 by omega]
    have y := (capture r g).returned (u/11-count r)
    rw [←run_add,show 11*count r+11*(u/11-count r)=u by omega,←h] at y
    have o : operand (start s)=33 := by
      rw [(east s (n:=27) (by decide)).read (by decide)]
      cases s.h with
      | mk a b c => cases a <;> cases b <;> cases c <;> decide
    rcases y.toggle.1 with x|x <;> omega
  obtain ⟨d,k,v⟩ := (loss r g).2.2 u (by unfold date;omega)
  have a := waiting s d (by omega)
  have e := waiting s (d+11) (by omega)
  rw [h,←run_add] at a
  rw [h,←run_add,period,←Nat.add_assoc] at e
  exact False.elim (v (a.trans e.symm))

private theorem rightCancel {s r : Tape} {t u : Nat}
    (h : run (start s) t=run (start r) u) (l : t≤u) : t=u := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le l
  rw [Nat.add_comm t d,run_add] at h
  have z : start s=run (start r) d := by
    apply Classical.byContradiction
    intro e
    apply run_ne_of_bounded (r:=max (endAt s) (endAt r+↑d)) e _ t h
    intro i hi
    rw [(endRow s).2 i (by omega),(Flare.Retry.Edge.later (endRow r) d).2 i (by omega)]
  rw [shifted z,Nat.add_zero]

theorem unique {s r : Tape} {t u : Nat}
    (h : run (start s) t=run (start r) u) : s=r ∧ t=u := by
  have e : t=u := by
    rcases Nat.le_total t u with g|g
    · exact rightCancel h g
    exact (rightCancel h.symm g).symm
  subst u
  have a : start s=start r := by
    apply Classical.byContradiction
    intro n
    apply run_ne_of_bounded (r:=max (endAt s) (endAt r)) n _ t h
    intro i hi
    rw [(endRow s).2 i (by omega),(endRow r).2 i (by omega)]
  have v := endRow s
  rw [a] at v
  exact ⟨(decoded s _ (endRow s)).symm.trans (by rw [a,decoded r _ v]),rfl⟩

end Rule30.Quick.Stop.Free.Port.Shelf
