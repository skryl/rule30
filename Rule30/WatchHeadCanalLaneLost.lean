import Rule30.WatchHeadCanalLaneRun

/-! At the marked launch, a highest changed site on the original,
parent or child ray excludes all marked parses. This diagnostic
allows arbitrary additional damage farther west. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Lane
open Ruler (frame)
open Fast (Clock)
open Compass.Pulse (Word)

private theorem reference (c : Clock) (j : Nat) (v : Word) (r : Nat)
    (a : r≤Fast.precision j v) :
    (c.E+c.offset (launch j v) (Fast.precision j v))%2^r=launch j v%2^r := by
  rw [c.offset_age]
  obtain ⟨b,g⟩ := Nat.pow_dvd_pow 2 a
  rw [g,Nat.mul_assoc,Nat.add_mul_mod_self_left]

theorem lost {c : Clock} {n r : Nat} {x : Row} (e : c.E+n=3584)
    (a : r=1 ∨ r=7 ∨ r=10) (h : Rightmost x (c.row n) (c.tap r)) :
    ¬c.Mark 2 1 x := by
  rintro ⟨j,w,f,p⟩
  let v := true::w
  let m := c.offset (launch j v) (Fast.precision j v)
  have z : ∀ i>c.tap (Fast.precision j v), i≤c.d → x i=c.row m i := (c.band ..).mp p
  have large : j+6≤Fast.precision j v := by simp [v,Fast.precision];omega
  have same (k : Nat) (l : k≤r) (u : k≤Fast.precision j v) :
      3584%2^k=launch j v%2^k := by
    have g : c.matchesAt (c.row n) (c.row m) k=true := by
      rw [c.band]
      intro i hi d
      have b {j : Nat} (t : k≤j) : c.tap j<i := by
        rcases Nat.lt_or_eq_of_le t with q|q
        · exact Int.lt_trans (c.decreasing q) hi
        rwa [←q]
      exact (h.2 i (b l)).symm.trans (z i (b u) d)
    have q := (c.residue ..).mp g
    rw [←e,←Nat.add_mod_mod,q,Nat.add_mod_mod]
    exact reference c j v k u
  have diff (l : r+1≤Fast.precision j v) : 3584%2^(r+1)≠launch j v%2^(r+1) := by
    intro q
    have g : c.check (c.row n) (launch j v) (r+1)=true :=
      (c.test ..).mpr (e ▸ q)
    have o : c.check (c.row m) (launch j v) (r+1)=true :=
      (c.test ..).mpr (reference c _ _ _ l)
    have u : c.tap r≤c.d := by unfold Clock.tap;omega
    have k := ((c.band ..).mp g _ (c.decrease r) u).trans
      ((c.band ..).mp o _ (c.decrease r) u).symm
    exact h.1 ((z _ (c.decreasing l) u).trans k.symm)
  have low : j≥min r 9 := by
    apply Decidable.byContradiction
    intro vj
    have q := same (j+1) (by omega) (by omega)
    have u : 2^(j+1)∣3584 := Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega : j+1≤9)) (by decide)
    rw [Nat.mod_eq_zero_of_dvd u,Fast.digit] at q
    exact Nat.ne_of_gt (Nat.two_pow_pos _) q.symm
  by_cases b : r=10
  · subst r
    have q : j=9 := by
      apply Decidable.byContradiction
      intro g
      have w := same 10 (by omega) (by omega)
      have v : 2^10 ∣ launch j v := Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega)) (Queue.aligned ..)
      rw [Nat.mod_eq_zero_of_dvd v] at w
      contradiction
    subst j
    apply diff (by omega)
    rw [formula,show v=true::w from rfl,Queue.body]
    simp [Bool.toNat]
    omega
  have g : r+1≤j := by omega
  apply diff (by omega)
  rw [Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.pow_dvd_pow 2 g) (Queue.aligned j v))]
  rcases a with rfl|rfl|rfl <;> first | contradiction | decide

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Lane
