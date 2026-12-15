import Rule30.WatchHeadCanalForkRun

/-! A highest discrepancy on the occupied data tap excludes
every occupied parse, at any position, on any Fast clock. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Fork
open Fast (Clock)
open Compass.Pulse (Word)

private theorem reference (c : Clock) (j : Nat) (v : Word) (r : Nat)
    (a : r≤Fast.precision j v) :
    (c.E+c.offset (launch j v) (Fast.precision j v))%2^r=launch j v%2^r := by
  rw [c.offset_age]
  obtain ⟨b,g⟩ := Nat.pow_dvd_pow 2 a
  rw [g,Nat.mul_assoc,Nat.add_mul_mod_self_left]

theorem noOne {c : Clock} {n j : Nat} {v : Word} {x : Row}
    (e : c.E+n=launch j (true::v))
    (h : Rightmost x (c.row n) (c.tap (j+1))) (k : Nat) (w : Word) :
    ¬c.parse x k (true::w)=true := by
  intro p
  let u := true::w
  let m := c.offset (launch k u) (Fast.precision k u)
  have z : ∀ i>c.tap (Fast.precision k u), i≤c.d → x i=c.row m i := (c.band ..).mp p
  have large : k+6≤Fast.precision k u := by simp [u,Fast.precision];omega
  have same (r : Nat) (l : r≤j+1) (s : r≤Fast.precision k u) :
      launch j (true::v)%2^r=launch k u%2^r := by
    have g : c.matchesAt (c.row n) (c.row m) r=true := by
      rw [c.band]
      intro i hi d
      have b {a : Nat} (t : r≤a) : c.tap a<i := by
        rcases Nat.lt_or_eq_of_le t with q|q
        · exact Int.lt_trans (c.decreasing q) hi
        rwa [←q]
      exact (h.2 i (b l)).symm.trans (z i (b s) d)
    have q := (c.residue ..).mp g
    rw [←e,←Nat.add_mod_mod,q,Nat.add_mod_mod]
    exact reference c k u r s
  have equal : j=k := by
    rcases Nat.lt_trichotomy j k with l|l|l
    · have g := same (j+1) (by omega) (by omega)
      have d : 2^(j+1) ∣ launch k u := Nat.dvd_trans (Nat.pow_dvd_pow 2 l) (Queue.aligned ..)
      rw [Fast.digit,Nat.mod_eq_zero_of_dvd d] at g
      exact False.elim (Nat.ne_of_gt (Nat.two_pow_pos j) g)
    · exact l
    have g := same (k+1) (by omega) (by omega)
    have d : 2^(k+1) ∣ launch j (true::v) := Nat.dvd_trans (Nat.pow_dvd_pow 2 l) (Queue.aligned ..)
    rw [Fast.digit,Nat.mod_eq_zero_of_dvd d] at g
    exact False.elim (Nat.ne_of_gt (Nat.two_pow_pos k) g.symm)
  subst k
  have q : (c.E+n)%2^(j+2)=launch j u%2^(j+2) := by
    rw [e,formula,formula,Nat.pow_add,Nat.mul_mod_mul_left,Nat.mul_mod_mul_left,
      show u=true::w from rfl,Queue.body,Queue.body]
    congr 1
    omega
  have g : c.check (c.row n) (launch j u) (j+2)=true := (c.test ..).mpr q
  have o : c.check (c.row m) (launch j u) (j+2)=true :=
    (c.test ..).mpr (reference c _ _ _ (by omega))
  have d : c.tap (j+1)≤c.d := by unfold Clock.tap;omega
  have r := ((c.band ..).mp g _ (c.decrease (j+1)) d).trans
    ((c.band ..).mp o _ (c.decrease (j+1)) d).symm
  exact h.1 ((z _ (c.decreasing (by omega)) d).trans r.symm)

theorem noMark {c : Clock} {n j : Nat} {v : Word} {x : Row}
    (e : c.E+n=launch j (true::v))
    (h : Rightmost x (c.row n) (c.tap (j+1))) (size mark : Nat) :
    ¬c.Mark size mark x := by
  rintro ⟨k,w,_,p⟩
  exact noOne e h k w p

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Fork
