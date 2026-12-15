import Rule30.CompassBellHeadsPace

/-!
A limitation of two monotone clocks. At each step the controller
can compare their blank lengths and use their residues modulo a
fixed period. It can hold a clock or move it forward. Adding a
multiple of H=2^j to the second clock is invisible until BOTH
clocks hit multiples of H simultaneously.

This concerns that particular observation interface. It excludes
neither arbitrary two-head scans of raw rows nor a different
representation of the tape.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Heads.Two
open Ring.Peak (level covers divides)

structure Point (n : Nat) where
  state : Fin n
  main : Nat
  aux : Nat

structure Machine (n p : Nat) where
  act : Fin n → Nat → Nat → Bool → Bool → Option (Fin n × Nat × Nat)

variable {n p i j v : Nat} {b c d e : Point n} {m : Machine n p}

def shift (v : Nat) (b : Point n) := {b with aux:=b.aux+v}

def move (b : Point n) (r : Fin n × Nat × Nat) : Point n :=
  ⟨r.1,b.main+r.2.1,b.aux+r.2.2⟩

def next (m : Machine n p) (b : Point n) : Option (Point n) :=
  (m.act b.state (b.main%p) (b.aux%p)
    (decide (level b.main<level b.aux))
    (decide (level b.aux<level b.main))).map (move b)

def joint (h : Nat) (b : Point n) := h∣b.main ∧ h∣b.aux

theorem later (a : next m b=some c) : b.main≤c.main ∧ b.aux≤c.aux := by
  rw [next] at a
  generalize m.act _ _ _ _ _=r at a
  cases r with
  | none => contradiction
  | some r =>
    cases Option.some.inj a
    exact ⟨Nat.le_add_right ..,Nat.le_add_right ..⟩

private theorem low (a : 0<i) (b : ¬2^j∣i) : level i<j :=
  Nat.lt_of_not_ge (fun h => b ((divides a j).mpr h))

private theorem unchanged (a : 0<i) (b : ¬2^j∣i) (c : 2^j∣v) :
    level (i+v)=level i := by
  have z : 0<i+v := by omega
  have f : ¬2^j∣i+v := fun g => b ((Nat.dvd_add_iff_left c).mpr g)
  have d := Nat.dvd_trans (Nat.pow_dvd_pow 2 (Nat.le_of_lt (low a b))) c
  have e := Nat.dvd_trans (Nat.pow_dvd_pow 2 (Nat.le_of_lt (low z f))) c
  exact Nat.le_antisymm
    ((divides a _).mp ((Nat.dvd_add_iff_left e).mpr (covers z)))
    ((divides z _).mp (Nat.dvd_add (covers a) d))

theorem invisible (a : 0<b.main) (h : 0<b.aux) (d : 2^j∣v) (period : p∣v)
    (z : ¬joint (2^j) b) :
    next m (shift v b)=(next m b).map (shift v) := by
  have residue : (b.aux+v)%p=b.aux%p := by
    rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd period,Nat.add_zero,Nat.mod_mod]
  have f : (level b.main<level (b.aux+v) ↔ level b.main<level b.aux) ∧
      (level (b.aux+v)<level b.main ↔ level b.aux<level b.main) := by
    by_cases q : 2^j∣b.aux
    · have small := low a (fun g => z ⟨g,q⟩)
      have x := (divides h _).mp q
      have y := (divides (by omega : 0<b.aux+v) _).mp (Nat.dvd_add q d)
      omega
    rw [unchanged h q d];simp
  have eq (r : Fin n × Nat × Nat) : move (shift v b) r=shift v (move b r) := by
    simp [move,shift,Nat.add_right_comm]
  simp only [next,shift,residue,f.1,f.2]
  rw [Option.map_map]
  exact congrArg (fun g => Option.map g _) (funext eq)

inductive Ends (m : Machine n p) : Point n → Point n → Prop
  | stop {b} : next m b=none → Ends m b b
  | step {b c d} : next m b=some c → Ends m c d → Ends m b d

theorem Ends.unique (x : Ends m b c) (y : Ends m b d) : c=d := by
  induction x with
  | stop h =>
    cases y with
    | stop => rfl
    | step e _ => simp [h] at e
  | step h _ ih =>
    cases y with
    | stop e => simp [h] at e
    | step e g => cases Option.some.inj (e.symm.trans h);exact ih g

theorem Ends.bounds (x : Ends m b c) : b.main≤c.main ∧ b.aux≤c.aux := by
  induction x with
  | stop => exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  | step h _ ih => have := later h;omega

theorem meet (d : 2^j∣v) (period : p∣v) (x : Ends m b c) (a : 0<b.main)
    (h : 0<b.aux) (y : Ends m (shift v b) e) (sep : e.aux≠c.aux+v) :
    ∃ r, joint (2^j) r ∧ Ends m r c := by
  induction x with
  | @stop b g =>
    by_cases z : joint (2^j) b
    · exact ⟨_,z,.stop g⟩
    have k : Ends m (shift v b) (shift v b) := .stop (by rw [invisible a h d period z,g];rfl)
    exact False.elim (sep (congrArg Point.aux (y.unique k)))
  | @step b u c g r ih =>
    by_cases z : joint (2^j) b
    · exact ⟨_,z,.step g r⟩
    have k : next m (shift v b)=some (shift v u) := by rw [invisible a h d period z,g];rfl
    have gt := later g
    cases y with
    | stop l => simp [k] at l
    | step l s =>
      cases Option.some.inj (l.symm.trans k)
      exact ih (by omega) (by omega) s sep

end Rule30.Rotor.Front.Pair.Compass.Bell.Heads.Two
