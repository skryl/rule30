import Rule30.WatchHeadCanalLaneGrowthContact

/-! If a marked parse is claimed after a genuine intervention,
its first address would have to be at least 9. The raw age then
excludes the required highest discrepancy. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Lane.Growth
open Fast (Clock)
open Compass.Pulse (Word)

private theorem reference (c : Clock) (j : Nat) (v : Word) (r : Nat)
    (a : r≤Fast.precision j v) :
    (c.E+c.offset (Queue.launch j v) (Fast.precision j v))%2^r=Queue.launch j v%2^r := by
  rw [c.offset_age]
  obtain ⟨b,g⟩ := Nat.pow_dvd_pow 2 a
  rw [g,Nat.mul_assoc,Nat.add_mul_mod_self_left]

theorem excluded {c : Clock} {n r : Nat} {x : Row} (e : c.E+n=3584)
    (a : r<9 ∨ r=10) (h : Rightmost x (c.row n) (c.tap r)) :
    ¬c.Mark 7 3 x := by
  rintro ⟨j,w,f,p⟩
  let v := true::w
  let m := c.offset (Queue.launch j v) (Fast.precision j v)
  have z : ∀ i>c.tap (Fast.precision j v), i≤c.d → x i=c.row m i := (c.band ..).mp p
  have large : j+6≤Fast.precision j v := by simp [v,Fast.precision];omega
  have same (k : Nat) (l : k≤r) (u : k≤Fast.precision j v) :
      3584%2^k=Queue.launch j v%2^k := by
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
  have diff (l : r+1≤Fast.precision j v) : 3584%2^(r+1)≠Queue.launch j v%2^(r+1) := by
    intro q
    have g : c.check (c.row n) (Queue.launch j v) (r+1)=true :=
      (c.test ..).mpr (e ▸ q)
    have o : c.check (c.row m) (Queue.launch j v) (r+1)=true :=
      (c.test ..).mpr (reference c _ _ _ l)
    have u : c.tap r≤c.d := by unfold Clock.tap;omega
    have k := ((c.band ..).mp g _ (c.decrease r) u).trans
      ((c.band ..).mp o _ (c.decrease r) u).symm
    exact h.1 ((z _ (c.decreasing l) u).trans k.symm)
  have low : 9≤j := by omega
  by_cases b : r=10
  · subst r
    have q : j=9 := by
      apply Decidable.byContradiction
      intro g
      have w := same 10 (by omega) (by omega)
      have v : 2^10 ∣ Queue.launch j v := Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega)) (Queue.aligned ..)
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
  have z : 2^(r+1)∣3584 := Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega : r+1≤9)) (by decide)
  exact Nat.mod_eq_zero_of_dvd z

variable (n : Nat)

theorem damaged {r t : Nat} (l : t≤63810) (u : r<9 ∨ r=10) :
    ¬(sender n true false).Mark 7 3 (damage 0 n r t (63810-t)) := by
  apply excluded (n:=3545) (e:=rfl) u
  rw [positiveTap,positiveRow]
  exact Lane.contrast 0 n (by rw [show T 0=63810 from rfl];omega)

set_option exponentiation.threshold 40000
set_option maxHeartbeats 2000000
set_option Elab.async false

private theorem pass :
    valid 0xd399 ∧ Lane.seen 0xd399 Lane.span 0xd399 ∧
    Lane.seen 0xd399 20016 0x8132 := by decide +kernel

theorem vetoSite : edit 0 n 4 6930=veto n := by
  rw [edit,(pins 0 n).2.1]
  rfl

theorem vetoChild :
    run (veto n) 56880 (station 0 n+13)=false := by
  have u := (seedHigh 0 n).sample 0 385 0 (by decide) (by decide) points.2.2.2.2.2.1
  have h := u.absolute.change (j:=12) (by decide)
  rw [show root 0 n+↑(P 0*385:Nat)+↑(12:Nat)=root 0 n+12+6930 by
    rw [show P 0=18 from rfl];omega] at h
  have p : High (veto n) (root 0 n+6930) 0 0xd399 := by
    rw [veto]
    rw [show (Lane.sender 0 n true).x=board 0 n true from Lane.initial 0 n,
      show P 0*385=6930 from rfl] at h
    exact h
  have q := (p.reading pass.1 pass.2.1 0 3160 1
    (by decide) (by decide) pass.2.2).absolute 0
  rw [show P 0*3160=56880 from rfl,show root 0 n+6930+↑(56880:Nat)+↑(0:Nat)=station 0 n+13 by
      unfold root;rw [show T 0=63810 from rfl];omega] at q
  exact q.trans (by decide +kernel)

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Lane.Growth
