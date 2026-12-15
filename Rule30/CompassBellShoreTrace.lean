import Rule30.CompassBellShoreGate

/-!
A stationary detector with a seven-tick history. It samples only site
two. Its last sample is the normally high bit that a mark cancels.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Shore

/-- Ending at tick t, look for 0???0?00 at one fixed site. -/
def Heard (x : Row) (t : Nat) :=
  7≤t ∧ run x (t-7) 2=false ∧ run x (t-3) 2=false ∧
  run x (t-1) 2=false ∧ run x t 2=false

private theorem lab_period (t : Nat) : run wall t 2=wall (2+105*(↑(t%52):Int)) := by
  rw [lab]
  exact repeat_at (by omega)

private theorem missing (u : Fin 52) :
    ¬(wall (2+105*↑u.val)=false ∧ wall (2+105*(↑u.val+4))=false ∧
      wall (2+105*(↑u.val+6))=false ∧ wall (2+105*(↑u.val+7))=false) := by
  decide +revert +kernel

theorem absent (t : Nat) : ¬Heard wall t := by
  rintro ⟨le,a,b,c,d⟩
  let u : Fin 52 := ⟨(t-7)%52,by omega⟩
  have h : u.val=(t-7)%52 := rfl
  rw [lab] at a b c d
  apply missing u
  exact ⟨(repeat_at (by omega)).trans a,(repeat_at (by omega)).trans b,
    (repeat_at (by omega)).trans c,(repeat_at (by omega)).trans d⟩

variable {x : Row} {s t : Nat}

theorem Ready.before_site (h : Ready x s) (lo : t<due s) : run x t 2=run wall t 2 :=
  light_cone fun j _ e => h j (by unfold due at lo;unfold port;omega)

theorem Ready.no_early (h : Ready x s) (lt : t<due s) : ¬Heard x t := by
  rw [Heard,h.before_site (by omega),h.before_site (by omega),
    h.before_site (by omega),h.before_site lt]
  exact absent _

theorem readout (v : legal s) {b : Bool}
    (prior : ∀ j, 0<j → j≤7 → run x (due s-j) 2=run wall (due s-j) 2)
    (current : run x (due s) 2=(decide (13 ∣ s) && !b)) :
    Heard x (due s) ↔ 13 ∣ s ∧ b=true := by
  have lo : 7≤due s := by unfold due;omega
  by_cases a : 13 ∣ s
  · rw [Heard,prior 7 (by decide) (by decide),prior 3 (by decide) (by decide),
      prior 1 (by decide) (by decide),
      current,lab_period,lab_period,lab_period,decide_eq_true a,
      show (due s-7)%52=11 by unfold due age;omega,
      show (due s-3)%52=15 by unfold due age;omega,
      show (due s-1)%52=17 by unfold due age;omega]
    rw [and_iff_right lo,and_iff_right (by decide +kernel),and_iff_right (by decide +kernel),
      and_iff_right (by decide +kernel),and_iff_right a,Bool.true_and,Bool.not_eq_false']
  have eq : run x (due s) 2=run wall (due s) 2 := by
    have r : Ready wall s := fun _ _ => rfl
    rw [current,r.received v,decide_eq_false a,Bool.false_and,Bool.false_and]
  rw [Heard,prior 7 (by decide) (by decide),prior 3 (by decide) (by decide),
      prior 1 (by decide) (by decide),eq]
  exact iff_of_false (absent _) (fun e => a e.1)

theorem Ready.detect (h : Ready x s) (v : legal s) :
    Heard x (due s) ↔ 13 ∣ s ∧ x (port s)=true := by
  apply readout v _ (h.received v)
  intro j pos _
  exact h.before_site (by unfold due;omega)

theorem Entry.detect (a : Entry) (h : Ready x a.stamp) (word : x a.pin=a.head) :
    Heard x a.receipt ↔ a.hot := by
  rw [receipt,h.detect a.allowed,←a.active,Nat.dvd_iff_mod_eq_zero,
    show x (port a.stamp)=a.head from word,a.literal]
  omega

end Rule30.Rotor.Front.Pair.Compass.Bell.Shore
