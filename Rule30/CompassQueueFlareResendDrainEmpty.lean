import Rule30.CompassQueueFlareResendDrainRun

/-! A physical tap at an empty launch. A disagreement there
removes every empty parse, even at another command number.
This complements the occupied case in WatchHeadCanalNeedleReject. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Binary
open Fast (Clock)
set_option Elab.async false

theorem noEmpty {c : Clock} {n j b : Nat} {x : Row}
    (e : c.E+n=age j [])
    (h : Rightmost x (c.row n) (c.tap (j+1))) (k : Nat) :
    ¬parse c b x k []=true := by
  intro p
  let m := c.offset (age k []) (bits c b k [])
  have z : ∀ i>c.tap (bits c b k []), i≤c.d → x i=c.row m i := (c.band ..).mp p
  have large : k+3≤bits c b k [] := by unfold bits;omega
  have same (r : Nat) (l : r≤j+1) (s : r≤bits c b k []) :
      age j []%2^r=age k []%2^r := by
    have g : c.matchesAt (c.row n) (c.row m) r=true := by
      rw [c.band]
      intro i hi d
      have a {u : Nat} (t : r≤u) : c.tap u<i := by
        rcases Nat.lt_or_eq_of_le t with q|q
        · exact Int.lt_trans (c.decreasing q) hi
        rwa [←q]
      exact (h.2 i (a l)).symm.trans (z i (a s) d)
    have q := (c.residue ..).mp g
    rw [←e,←Nat.add_mod_mod,q,Nat.add_mod_mod]
    unfold m
    rw [c.offset_age]
    obtain ⟨u,v⟩ := Nat.pow_dvd_pow 2 s
    rw [v,Nat.mul_assoc,Nat.add_mul_mod_self_left]
  have eq : j=k := by
    rcases Nat.lt_trichotomy j k with l|l|l
    · have g := same (j+1) (by omega) (by omega)
      have d : 2^(j+1) ∣ age k [] := Nat.dvd_trans (Nat.pow_dvd_pow 2 l) (aligned ..)
      rw [digit,Nat.mod_eq_zero_of_dvd d] at g
      exact False.elim (Nat.ne_of_gt (Nat.two_pow_pos j) g)
    · exact l
    have g := same (k+1) (by omega) (by omega)
    have d : 2^(k+1) ∣ age j [] := Nat.dvd_trans (Nat.pow_dvd_pow 2 l) (aligned ..)
    rw [digit,Nat.mod_eq_zero_of_dvd d] at g
    exact False.elim (Nat.ne_of_gt (Nat.two_pow_pos k) g.symm)
  subst k
  have r := (parsed c (m:=b) e (Nat.zero_le _) j []).mpr ⟨rfl,rfl⟩
  have d : c.tap (j+1)≤c.d := by unfold Clock.tap;omega
  have f := c.decreasing (show j+1<bits c b j [] by omega)
  exact h.1 ((z _ f d).trans ((c.band ..).mp r _ f d).symm)

end Rule30.Rotor.Front.Pair.Compass.Queue.Binary
