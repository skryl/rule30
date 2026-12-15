import Rule30.DrainCompiled

/-! The pulse occurs at just one binary pop. The following empty
configuration persists and its phase is zero. -/
namespace Rule30.Drain
open Plan (Target)
open Machine (Safe path)
variable (p : Target) (w : Word)

abbrev Final (n : Nat) := Safe (initial p w) (machine p).terminal n

theorem after (n : Nat) (f : Final p w n) (j : Nat) (l : n<j) :
    trace p w j=(machine p).place 0 [] := by
  change path (initial p w) j=_
  rw [show j=n+(1+(j-n-1)) by omega,Machine.split,f.final,Machine.split]
  change path (CTS.next (machine p).terminal) _=_
  rw [Machine.empty,Machine.sink]

theorem identify (n : Nat) (e : (trace p w n).tape=[true]) :
    Final p w n := by
  obtain ⟨j,_,f⟩ := terminal p w ((singleton p w).mpr ⟨n,e⟩)
  rcases Nat.lt_trichotomy n j with l|rfl|l
  · exact False.elim ((f.earlier n l).2.1 e)
  · exact f
  rw [after p w j f n l] at e
  contradiction

theorem unique (n j : Nat) (f : Final p w n) (g : Final p w j) : n=j := by
  rcases Nat.lt_trichotomy n j with l|e|l
  · have r := (g.earlier n l).2.1
    rw [f.final] at r
    exact False.elim (r rfl)
  · exact e
  have r := (f.earlier j l).2.1
  rw [g.final] at r
  exact False.elim (r rfl)
theorem phase_count (n : Nat) (f : Final p w n) (j : Nat) (l : j≤n) :
    (trace p w j).phase.val=j%(machine p).period := by
  induction j with
  | zero => exact (Nat.zero_mod _).symm
  | succ j ih =>
    have a := (f.earlier j l).1
    have b := ih (by omega)
    change (path (initial p w) j).phase.val=_ at b
    change (path (initial p w) (j+1)).phase.val=_
    rw [Machine.split]
    generalize path (initial p w) j=c at *
    obtain ⟨i,_|⟨_,_⟩⟩ := c
    · exact False.elim (a rfl)
    change (i.val+1)%(machine p).period=(j+1)%(machine p).period
    change i.val=j%(machine p).period at b
    rw [b,Nat.mod_add_mod]

theorem normalized (n : Nat) (f : Final p w n) : (machine p).period ∣ n+1 := by
  have e := phase_count p w n f n (Nat.le_refl _)
  change (path (initial p w) n).phase.val=_ at e
  rw [f.final] at e
  apply Nat.dvd_of_mod_eq_zero
  rw [←Nat.mod_add_mod,←e,(machine p).high_terminal.1,Nat.mod_self]

end Rule30.Drain
