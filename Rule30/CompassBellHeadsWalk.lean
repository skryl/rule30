import Rule30.CompassBellHeadsScan

/-!
A single moving head advances one strobe on a failed test. The test
uses one or two stationary heads. The numerical indices in Walk are
trace annotations. No transition inspects them.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Heads
open HeadPilot (q live)
open Ring.Peak (level gap covers divides)

abbrev Probe := Row → Bool → Prop

def beat (z : Row) : Probe := fun x b =>
  ∃ r, inspect x z z r ∧ b=(r.1 && !r.2)

def reach (z : Row) : Probe := fun x b =>
  ∃ r, inspect x z z r ∧ b=r.1

def matchBand (y z : Row) : Probe := fun x b =>
  ∃ r, inspect x y z r ∧ b=r.1

inductive Walk (f : Probe) (x : Row) : Nat → Nat → Prop
  | stop {t} : f (q.after x t) true → Walk f x t t
  | step {t u} : f (q.after x t) false → Walk f x (t+1) u → Walk f x t u

variable {x y z : Row} {f : Probe} {s t u v w : Nat} {b : Bool}

private theorem outcome (x y : Row) (a : 0<u) (g : Result → Bool) (p : Prop)
    (h : ∀ r, inspect x y (live u) r → (g r=true ↔ p)) :
    (∃ r, inspect x y (live u) r ∧ b=g r) ↔ (b=true ↔ p) := by
  constructor
  · rintro ⟨r,c,rfl⟩;exact h r c
  intro e
  obtain ⟨r,g',_⟩ := total x y a
  have c : inspect x y (live u) r := ⟨_,g'⟩
  exact ⟨r,c,Bool.eq_iff_iff.mpr (e.trans (h r c).symm)⟩

theorem beaten (a : 0<u) (d : 0<s) :
    beat (live u) (live s) b ↔ (b=true ↔ level u<level s) :=
  outcome (live s) (live u) a (fun r => r.1 && !r.2) _ (fun _ => strict d a)

theorem reached (a : 0<u) :
    reach (live u) (live s) b ↔ (b=true ↔ gap u ∣ s) :=
  outcome (live s) (live u) a Prod.fst _ (fun _ => threshold a)

theorem matched (a : 0<u) (e : s≤t) :
    matchBand (live t) (live u) (live s) b ↔ (b=true ↔ gap u ∣ t-s) :=
  outcome (live s) (live t) a Prod.fst _ (fun _ => agrees a e)

theorem walk {t : Nat} (a : t≤u)
    (tests : ∀ i, t≤i → i≤u → ∀ b, f (q.after x i) b ↔ (b=true ↔ i=u)) :
    Walk f x t v ↔ v=u := by
  by_cases eq : t=u
  · subst t
    constructor
    · intro h
      cases h with
      | stop => rfl
      | step c _ => exact False.elim (Bool.false_ne_true (((tests _ a a _).mp c).mpr rfl))
    rintro rfl
    exact .stop ((tests _ a a _).mpr (by simp))
  have z := tests t (Nat.le_refl _) a
  have p := walk (show t+1≤u by omega)
    (fun i h => tests i (by omega))
  constructor
  · intro h
    cases h with
    | stop c => exact False.elim (eq (((z _).mp c).mp rfl))
    | step _ g => exact p.mp g
  intro h
  exact .step ((z _).mpr (by simp [eq])) (p.mpr h)
termination_by u-t
decreasing_by omega

/-- A strict record appears after exactly one interval of the old row. -/
theorem firstBeat (a : 0<s) :
    Walk (beat (q.after (live s) t)) (live s) (t+1) v ↔ v=t+gap (s+t) := by
  have pos : 0<s+t := by omega
  have g : 0<gap (s+t) := Nat.two_pow_pos _
  apply walk (by omega)
  intro i lo hi b
  rw [Ring.advance,Ring.advance,beaten pos (by omega)]
  apply iff_congr Iff.rfl
  constructor
  · intro h
    have d : gap (s+t) ∣ s+i := (divides (by omega) _).mpr (Nat.le_of_lt h)
    have e : gap (s+t) ∣ i-t := by
      rw [show i-t=s+i-(s+t) by omega]
      exact Nat.dvd_sub d (covers pos)
    have := Nat.le_of_dvd (by omega : 0<i-t) e
    omega
  rintro rfl
  have d := Ring.Peak.doubles pos
  rw [←Nat.add_assoc]
  apply Nat.lt_of_not_ge
  intro h
  have e : gap (s+t+gap (s+t))≤gap (s+t) := Nat.pow_le_pow_right (by decide) h
  omega

/-- Walk to a fixed comparison mark within one of its intervals. -/
theorem firstReach (a : 0<s+u) (lo : t≤u) (short : u-t<gap (s+u)) :
    Walk (reach (q.after (live s) u)) (live s) t v ↔ v=u := by
  apply walk lo
  intro i small big b
  rw [Ring.advance,Ring.advance,reached a]
  apply iff_congr Iff.rfl
  constructor
  · intro h
    by_cases e : i=u
    · exact e
    have g : gap (s+u) ∣ u-i := by
      rw [show u-i=s+u-(s+i) by omega]
      exact Nat.dvd_sub (covers a) h
    have := Nat.le_of_dvd (by omega : 0<u-i) g
    omega
  rintro rfl
  exact covers a

/-- Pin a winning trial. Move the old reference until its blank run
reaches the pinned one. The two end positions are separate outputs. -/
def Chase (x : Row) (t u v : Nat) :=
  Walk (beat (q.after x t)) x (t+1) u ∧
  Walk (reach (q.after x u)) x t v

def hop (x : Row) (t u : Nat) := ∃ v, Chase x t u v

theorem chase (a : 0<s) :
    Chase (live s) t u v ↔ u=t+gap (s+t) ∧ v=u := by
  rw [Chase,firstBeat a]
  apply and_congr_right
  rintro rfl
  have g : 0<gap (s+t) := Nat.two_pow_pos _
  have h := Ring.Peak.doubles (show 0<s+t by omega)
  rw [Nat.add_assoc] at h
  exact firstReach (by omega) (by omega) (by omega)

theorem link (a : 0<s) (h : Ring.Peak.crest (live s) t) :
    hop (live s) t u ↔ Ring.Peak.Link (live s) t u := by
  simp only [hop,chase a,exists_and_left,exists_eq,and_true,
    Ring.Peak.pair_iff a,and_iff_right ((Ring.Peak.record_iff a).mp h)]

end Rule30.Rotor.Front.Pair.Compass.Bell.Heads
