import Rule30.CompassQueueFlareRunwayHeads

/-! A defect at an earlier data tap on the moving frame can
allow a later parse only at a specific address. That address
is off the ordinary three-digit command grid. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Retry.Anchor.Runway
open Fast (Clock precision digit)
open Pulse (Word)

variable {c : Clock} {n j k l r : Nat} {x : Row} {u v : Word}

theorem reference (c : Clock) (l : Nat) (v : Word) (r : Nat) (a : r≤precision l v) :
    (c.E+c.offset (launch l v) (precision l v))%2^r=launch l v%2^r := by
  rw [c.offset_age]
  obtain ⟨b,g⟩ := Nat.pow_dvd_pow 2 a
  rw [g,Nat.mul_assoc,Nat.add_mul_mod_self_left]

theorem compare (p : c.parse x l v=true) (a : r≤precision l v)
    (h : (c.E+n)%2^r=launch l v%2^r) :
    ∀ i>c.tap r,i≤c.d → x i=c.row n i := by
  let m := c.offset (launch l v) (precision l v)
  have z : ∀ i>c.tap (precision l v),i≤c.d → x i=c.row m i := (c.band ..).mp p
  have s : c.check (c.row m) (launch l v) r=true :=
    (c.test ..).mpr (reference c _ _ _ a)
  have f : c.check (c.row n) (launch l v) r=true := (c.test ..).mpr h
  intro i g e
  have w : c.tap (precision l v)≤c.tap r := by
    rcases Nat.eq_or_lt_of_le a with b|b
    · simp [b]
    exact Int.le_of_lt (c.decreasing b)
  exact (z i (by omega) e).trans (((c.band ..).mp s i g e).trans
    ((c.band ..).mp f i g e).symm)

theorem onlyAddress (p : c.parse x l v=true)
    (h : Rightmost x (c.row n) (c.tap k)) (g : c.E+n=launch j u) (a : k<j) :
    l=k := by
  rcases Nat.lt_trichotomy l k with b|b|b
  · let m := c.offset (launch l v) (precision l v)
    have z : ∀ i>c.tap (precision l v),i≤c.d → x i=c.row m i := (c.band ..).mp p
    have r : c.matchesAt (c.row n) (c.row m) (l+1)=true := by
      rw [c.band]
      intro i w e
      have f : c.tap k≤c.tap (l+1) := by
        rcases Nat.eq_or_lt_of_le b with s|s
        · rw [←s];exact Int.le_refl _
        exact Int.le_of_lt (c.decreasing s)
      exact (h.2 i (by omega)).symm.trans
        (z i (Int.lt_trans (c.decreasing (by unfold precision;omega)) w) e)
    have y := (c.residue ..).mp r
    have f := reference c l v (l+1) (by unfold precision;omega)
    change (c.E+m)%2^(l+1)=_ at f
    rw [←Nat.add_mod_mod,←y,Nat.add_mod_mod,g,digit,
      Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega : l+1≤j))
        (aligned ..))] at f
    exact False.elim ((Nat.ne_of_gt (Nat.two_pow_pos l)) f.symm)
  · exact b
  have e : (c.E+n)%2^(k+1)=launch l v%2^(k+1) := by
    rw [g,Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.pow_dvd_pow 2 a) (aligned ..)),
      Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.pow_dvd_pow 2 b) (aligned ..))]
  exact False.elim (h.1 (compare p (by unfold precision;omega) e _ (c.decrease k)
    (by unfold Clock.tap;omega)))

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Retry.Anchor.Runway
